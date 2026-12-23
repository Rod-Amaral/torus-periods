import TorusFiveArborBranchRayTipClear
namespace Torus.Pencil.Arbor.Depth.BranchRay.Tips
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
open Torus.Pencil.Arbor.Depth.Tip
variable {J L H₀:ZMod 3}

theorem toll_zero (H:Lip 3 z) (T:Tint 3 (m+1) t z f)
    (X:x<3^m) (C:f (put i x)=A) (K:t<4)
    (P:∀r:F,r≠0→cross m 4 r z i x≤q) (Q:q<groupSize 3 m (f ∘ put l) A)
    (W:∀y<3^m,f (put l y)=A→∀r:F,r≠0→0<cross m 4 r z l y→
      PartialPrefix 3 m 4 (child z l) (f ∘ put l) A):
    toll m 4 z i x l=0:=by
  have E (r:F) (R:r≠0):mass 3 m 4 z i x r l=0:=by
    by_contra! L
    obtain ⟨O,y,Y,V⟩:=mass_witness (Nat.pos_of_ne_zero L)
    have D₁:=V.color T X Y C K
    have D₂:=W y Y D₁ r R (V.symm.positive O.symm X)
    exact Q.not_ge ((V.all H O Y D₁ D₂).trans (P _ R))
  rw [toll,E _ (by decide),E _ (by decide),add_zero]

theorem toll_bound (H:Lip 3 z) (T:Tint 3 (m+1) t z f)
    (X:x<3^m) (C:f (put i x)=A) (K:t<4)
    (P:∀r:F,r≠0→cross m 4 r z i x≤q)
    (W:q<groupSize 3 m (f ∘ put l) A→
      ∀y<3^m,f (put l y)=A→∀r:F,r≠0→0<cross m 4 r z l y→
      PartialPrefix 3 m 4 (child z l) (f ∘ put l) A):
    toll m 4 z i x l≤q:=by
  by_cases Q:q<groupSize 3 m (f ∘ put l) A
  · rw [toll_zero H T X C K P Q (W Q)]
    exact Nat.zero_le _
  exact (toll_le T X C K l).trans (by omega)

theorem peel {u v s:ℕ} (p₁:u≤q) (p₂:v≤q)
    (e₁:q<s→u=0) (e₂:q<t→v=0)
    (big:q<s∨q<t):u+v≤q:=by omega
end Torus.Pencil.Arbor.Depth.BranchRay.Tips
