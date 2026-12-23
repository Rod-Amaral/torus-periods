import TorusFiveArborBranchRayGateSplit
namespace Torus.Pencil.Arbor.Depth.BranchRay.Gate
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
open Torus.Pencil.Arbor.Depth.Quorum
open Torus.Pencil.Arbor.Depth.Chord
variable {l' C U₀ V₀:F} {N J₀ M M₀ b' x' y':ℕ}
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 5000
variable {V:Finset ℕ}
variable {L:F→Quorum.Poll} {D₀:Quorum.Poll}
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
open Torus.Pencil.Arbor.Depth.BranchRay.Zebra
variable {M₁:F→F→ℕ}
open Torus.Chain.Canopy.Last
open Torus.Pencil.Arbor.Depth.BranchRay.Fern
open Torus.Pencil.Arbor.Depth.BranchRay.Thicket
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.Jetty
variable {κ:F→F}
open Torus.Pencil.Arbor.Depth.BranchRay.Frost
open Torus.Pencil.Arbor.Depth.BranchRay.Floe
open Torus.Pencil.Arbor.Depth.BranchRay.Ice
open Torus.Pencil.Arbor.Depth.BranchRay.Rime
variable {u₀ v₀:ℤ} {I J O α β γ:F}
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Porch
variable {h₀ h₁:F}
open Torus.Pencil.Arbor.Depth.BranchRay.Frostline
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {σ:ℕ→ℕ} {Z:ℕ→ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Firth
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ m₁ m₂ m₃:ℕ}
open Torus.Pencil.Arbor.Depth.BranchRay.Fen
open Torus.Pencil.Arbor.Depth.Shoal
open Torus.Pencil.Arbor.Depth.BranchRay.Ferry
open Torus.Pencil.Arbor.Depth.BranchRay.Forest
open Torus.Pencil.Arbor.Depth.BranchRay.Forge
open Torus.Pencil.Arbor.Depth.BranchRay.Foray
open Torus.Pencil.Arbor.Depth.BranchRay.Glen
open Torus.Pencil.Arbor.Depth.BranchRay.Moment
open Torus.Pencil.Arbor.Depth.BranchRay.Glass

theorem focus (T:PartialPrefix 3 (m+1) d z f A) (I:i≠l) (J:i≠h) (K:l≠h)
    (W:∀x<3^(m+1),f x=A → load (m+1) d r z x≤q)
    (X:2*q<matrix f m i A) (Y:q<matrix f m l A) (Z:q<matrix f m h A)
    (D:3*q<matrix f m l A+matrix f m h A):
    ∃B:F,stripe m f (tint 3 d z) A i B=matrix f m i A:=by
  let g:=tint 3 d z
  have P:=split T I J K W
  rw [←stripe_sum m f g A i] at X
  rw [←shifted_sum f g A l m (r*(l-i))] at Y D
  rw [←shifted_sum f g A h m (r*(h-i))] at Z D
  rcases full X Y Z D (P 0) (P 1) (P 2) with Q|Q|Q
  · exact ⟨0,Q.trans (stripe_sum _ _ _ _ _)⟩
  · exact ⟨1,Q.trans (stripe_sum _ _ _ _ _)⟩
  exact ⟨2,Q.trans (stripe_sum _ _ _ _ _)⟩

theorem aligned (H:Lip 3 z) (T:PartialPrefix 3 (m+1) d z f A)
    (S:stripe m f (tint 3 d z) A i B=matrix f m i A):
    PartialPrefix 3 m d (child z i) (f ∘ put i) A:=by
  intro x X C y Y D
  have V:=T _ (put_lt i X) C _ (put_lt i Y) D
  have E:=equal_tint V ((stripe_eq S Y D).trans (stripe_eq S X C).symm)
  rw [dy H,pow_succ'] at E
  exact (mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)≠0)).mp E

theorem force (H:Lip 3 z) (T:PartialPrefix 3 (m+1) d z f A) (I:i≠l) (J:i≠h) (K:l≠h)
    (W:∀x<3^(m+1),f x=A → load (m+1) d r z x≤q)
    (X:2*q<matrix f m i A) (Y:q<matrix f m l A) (Z:q<matrix f m h A)
    (D:3*q<matrix f m l A+matrix f m h A):
    PartialPrefix 3 m d (child z i) (f ∘ put i) A:=by
  obtain ⟨_,E⟩:=focus T I J K W X Y Z D
  exact aligned H T E

theorem less (H:Lip 3 z)
    (W:∀x<3^(m+1),f x=A → load (m+1) d r z x≤q)
    (Q:q<3*(v+1)) (i:F) (x:ℕ) (X:x<3^m) (C:f (put i x)=A):load m d r (child z i) x≤v:=by
  have :=W _ (put_lt i X) C
  rw [load_step H] at this
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Gate
