import TorusFiveArborBranchRayIsleSplit
namespace Torus.Pencil.Arbor.Depth.BranchRay.Iris
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Arbor.Depth.Sector Torus.Pencil.Arbor.Depth.BranchRay
open Torus.Pencil.Arbor.Depth.Reciprocal
open Torus.Pencil.Arbor.Depth.BranchRay.Moment
open Torus.Pencil.Arbor.Depth.BranchRay.Tide
open Torus.Pencil.Arbor.Depth.BranchRay.Wake
variable {a b d n t k j x y q w v u c e h m:ℕ} {U V:Finset ℕ}
local notation "F" => ZMod 3
variable {z:ℕ→ℤ} {f:ℕ→F}
variable {i l r o s:F} {M:F→F→ℤ} {E:F→ℕ} {N:F→ℤ}
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

/-- A ternary slope branch of depth t and its three projected multiplicities. -/
structure Law (t e:ℕ) (N:F→ℤ):Prop where
  size:e≤3^(t+1)
  congr:∀a:ℕ,3^a<e → ∀i l:F,(3:ℤ)^a∣N i-N l
  each:∀a:ℕ,2*3^a<e → ∀i:F,(3:ℤ)^a∣N i

def rowSum (M:F→F→ℤ) (i:F):ℤ:=∑u:F,M i u

def line (M:F→F→ℤ) (s u i:F):ℤ:=M i (u+s*i)

def level (M:F→F→ℤ) (t:ℕ) (s:F):Prop:=∀u:F,(∑i:F,line M s u i)=3^t

structure Frame (M:F→F→ℤ) (t:ℕ) (E:F→ℕ):Prop where
  law:∀s u:F,Law t (E s) (line M s u)
  flat:∀s:F,0<E s → level M t s

theorem three {α:Type} [AddCommMonoid α] (f:F→α) (I:i≠l) (J:i≠o) (K:l≠o):
    ∑r:F,f r=f i+f l+f o:=by
  have P:(univ:Finset F)={i,l,o}:=by
    ext x
    simp only [mem_univ,mem_insert,mem_singleton,true_iff]
    exact (show ∀i l o x:F,i≠l → i≠o → l≠o → x=i ∨ x=l ∨ x=o by decide) i l o x I J K
  rw [P,sum_insert (by simp [I,J]),sum_pair K,add_assoc]

theorem change (N:F→ℤ) (i:F) (R:r≠0):(∑u:F,N (i+u*r))=∑u:F,N u:=by
  let g:F→F:=fun u=>i+u*r
  have K:Function.Injective g:=fun _ _ W=>mul_right_cancel₀ R (add_left_cancel W)
  exact Equiv.sum_comp (Equiv.ofBijective g (Finite.injective_iff_bijective.mp K)) N

theorem line_sum (M:F→F→ℤ) (s i:F):(∑u:F,line M s u i)=rowSum M i:=by
  simp only [line,add_comm _ (s*i)]
  simpa only [mul_one,rowSum] using Iris.change (M i) (s*i) one_ne_zero

theorem total (P:level M t s):(∑i:F,rowSum M i)=3*3^t:=by
  simp_rw [←line_sum M s]
  rw [sum_comm]
  simp [P _,ZMod.card]

theorem incidence (M:F→F→ℤ) (i u:F):
    (∑s:F,∑j:F,M j (u+s*(j-i)))+rowSum M i=3*M i u+∑j:F,rowSum M j:=by
  rw [sum_comm]
  have K (j:F):(∑s:F,M j (u+s*(j-i)))=
      (if j=i then 3*M i u-rowSum M i else 0)+rowSum M j:=by
    by_cases J:j=i
    · subst j
      simp [ZMod.card]
    rw [ite_eq_right J,zero_add]
    exact Iris.change (M j) u (sub_ne_zero.mpr J)
  simp_rw [K]
  rw [sum_add_distrib]
  simp
  ring

theorem balance (P:level M t r) (Q:level M t s) (I:r≠s) (J:r≠o) (K:s≠o) (i u:F):
    3*line M o u i+3^t=rowSum M i+∑j:F,line M o u j:=by
  have H:=incidence M i (u+o*i)
  have D (w:F):(∑j:F,M j (u+o*i+w*(j-i)))=∑j:F,line M w (u+o*i-w*i) j:=by
    refine sum_congr rfl fun j _=>?_
    unfold line;ring_nf
  rw [three _ I J K,D,D,D,P _,Q _,add_sub_cancel_right,total P] at H
  unfold line at *
  linarith
end Torus.Pencil.Arbor.Depth.BranchRay.Iris
