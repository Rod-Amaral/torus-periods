import TorusFiveArborBranchRayMatrixClan
namespace Torus.Pencil.Arbor.Depth.BranchRay.Matrix
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
open Torus.Pencil.Arbor.Depth.Trine
open Torus.Pencil.Arbor.Depth.Halves
variable {p s : ℕ} [Fact p.Prime] {U : Finset ℕ}
open Torus.Pencil.Arbor.Depth.Sector
variable {w w' q' : ℕ}
variable {e h h' o:ZMod 3}
open Torus.Pencil.Arbor.Depth.Canopy
open Torus.PrimeBudget
variable {R : ℕ}
variable {u₁ u₂ : ℕ}
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Groups
variable {I J L P R₀ S U₀ V W Y:ZMod 3}
open Torus.Chain.Canopy.Last
variable {u₀ v₀ c₀ t₀ b₀ p₀:ℤ}
variable {E₀:F→F}
variable {I₀ J₀ L₀:ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {v₁:ℕ→ℤ}
variable {α β κ ι:F}
open Torus.Pencil.Arbor.Depth.BranchRay.Apex

theorem crowd (H:Lip 3 z) (T:Tint 3 (m+1) d z f) (S:Solid 3 m (f ∘ put i) A)
    (N:l≠i) (X:x<3^m) (Q:A-f (put l x)=r*(i-l)):
    3^m≤load (m+1) d r z (put l x):=by
  have K:=T.count (i:=l) X rfl (Ne.symm N) Q
  rw [full_size S] at K
  rw [load_step H]
  exact K.trans ((single_le_sum (f:=mass 3 m d z l x r)
    (fun _ _=>Nat.zero_le _) (mem_univ i)).trans (Nat.le_add_right _ _))

theorem absent (H:Lip 3 z) (T:Tint 3 (m+1) d z f) (S:Solid 3 m (f ∘ put i) A)
    (N:l≠i) (X:x<3^m) (M:∀y<3^(m+1),load (m+1) d r z y<3^m):
    A-f (put l x)≠r*(i-l):=fun Q=>(M _ (put_lt l X)).not_ge (crowd H T S N X Q)

theorem one_color (H:Feasible 3 (m+1) n z) (T:Tint 3 (m+1) d z f) (R:Room 3 m d z)
    (S:Solid 3 m (f ∘ put i) A):Solid 3 (m+1) f A:=by
  obtain ⟨r,P,M⟩:=R
  intro u U
  obtain ⟨l,x,X,rfl⟩:=breakdown U
  by_cases N:l=i
  · subst l;exact S _ X
  obtain ⟨o,O,J⟩:=(show ∀i l:F,∃o:F,o≠i ∧ o≠l by decide) i l
  have D₁:=absent H.lip T S N X M
  by_cases Z:Solid 3 m (f ∘ put o) A
  · have D₂:=absent H.lip T Z J.symm X M
    have K:∀i l o r a b:F,l≠i → o≠i → o≠l → r≠0 →
      a-b≠r*(i-l) → a-b≠r*(o-l) → b=a:=by decide +kernel
    exact K i l o r _ _ N O J P D₁ D₂
  unfold Solid at Z
  push Not at Z
  obtain ⟨y,Y,W⟩:=Z
  have D₂:=absent H.lip T S O Y M
  have K:∀i l o r a b c:F,l≠i → o≠i → o≠l → r≠0 →
    a-b≠r*(i-l) → a-c≠r*(i-o) → c≠a →
    b=a ∨ a-b=(-r)*(i-l) ∧ c-b=(-r)*(o-l):=by decide +kernel
  rcases K i l o r A (f (put l x)) (f (put o y)) N O J P D₁ D₂ W with L|⟨L,V⟩
  · exact L
  have C:=T.count (i:=l) X rfl (Ne.symm N) L
  have B₁:=T.count (i:=l) X rfl J V
  rw [full_size S] at C
  have D:0<groupSize 3 m (f ∘ put o) (f (put o y)):=card_pos.mpr
    ⟨y,mem_filter.mpr ⟨mem_range.mpr Y,rfl⟩⟩
  have F₁:mass 3 m d z l x (-r) o + mass 3 m d z l x (-r) i ≤ cross m d (-r) z l x:=by
    rw [←sum_pair O]
    exact sum_le_sum_of_subset (subset_univ _)
  have E:=load_any (d:=d) H.free (put_lt l X) (neg_ne_zero.mpr P)
  rw [load_step H.lip] at E
  exfalso;omega
end Torus.Pencil.Arbor.Depth.BranchRay.Matrix
