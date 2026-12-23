import TorusFiveArborBranchRayIrisLines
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

theorem congr_one (G:Frame M t E) (D:3^a<E s) (i j:F):
    (3:ℤ)^a∣rowSum M i-rowSum M j:=by
  rw [←line_sum M s,←line_sum M s,←sum_sub_distrib]
  exact dvd_sum (fun u _=>(G.law s u).congr a D i j)

theorem each_one (G:Frame M t E) (D:2*3^a<E s) (i:F):
    (3:ℤ)^a∣rowSum M i:=by
  rw [←line_sum M s]
  exact dvd_sum (fun u _=>(G.law s u).each a D i)

theorem each_cell (G:Frame M t E) (D:2*3^a<E s) (i u:F):(3:ℤ)^a∣M i u:=by
  have K:=(G.law s (u-s*i)).each a D i
  rwa [line,sub_add_cancel] at K

theorem congr_cross (G:Frame M t E) (D:3^a<E r) (Y:3^a<E s) (I:r≠s) (i j u v:F):
    (3:ℤ)^a∣M i u-M j v:=by
  let k:=((v-s*j)-(u-r*i))/(r-s)
  have H:k*(r-s)=(v-s*j)-(u-r*i):=div_mul_cancel₀ _ (sub_ne_zero.mpr I)
  have V:u-r*i+r*k=v-s*j+s*k:=by linear_combination H
  have K:=(G.law r (u-r*i)).congr a D i k
  have L:=(G.law s (v-s*j)).congr a Y k j
  simp only [line,sub_add_cancel,V] at K L
  simpa only [sub_add_sub_cancel] using dvd_add K L

theorem each_two (G:Frame M t E) (D:3^a<E r) (Y:0<E s) (I:r≠s) (i:F):
    (3:ℤ)^a∣rowSum M i:=by
  have H:=G.flat s Y 0
  have W:(3:ℤ)^a∣(∑j:F,M i (r*i+j*(s-r)))-(∑j:F,line M s 0 j):=by
    rw [←sum_sub_distrib]
    apply dvd_sum
    intro j _
    have P:=(G.law r (j*(s-r))).congr a D i j
    rw [line,line,add_comm,show j*(s-r)+r*j=s*j by ring] at P
    rwa [line,zero_add]
  rw [Iris.change (M i) (r*i) (sub_ne_zero.mpr I.symm),H] at W
  have B:a≤t:=by
    have :=(G.law r 0).size
    by_contra! L
    have :=Nat.pow_le_pow_right (by decide:0<3) L
    omega
  exact (dvd_sub_left (pow_dvd_pow (3:ℤ) B)).mp W

theorem congr_two (G:Frame M t E) (D:3^a<E r) (Y:0<E s) (I:r≠s) (J:r≠o) (K:s≠o)
    (V:2*3^a<E r ∨ 3^a<E s) (i j:F):(3:ℤ)^(a+1)∣rowSum M i-rowSum M j:=by
  have H:=G.flat r (lt_trans (by positivity) D)
  have L:=G.flat s Y
  have P:=Iris.balance H L I J K i 0
  have Q:=Iris.balance H L I J K j 0
  rw [show rowSum M i-rowSum M j=3*(line M o 0 i-line M o 0 j) by linarith,pow_succ']
  apply mul_dvd_mul_left
  rcases V with B|B
  · exact dvd_sub (each_cell G B _ _) (each_cell G B _ _)
  exact congr_cross G D B I _ _ _ _
end Torus.Pencil.Arbor.Depth.BranchRay.Iris
