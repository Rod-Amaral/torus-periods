import TorusFiveArborBranchRayFrostResidue
namespace Torus.Pencil.Arbor.Depth.BranchRay.Frost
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


theorem Blocks.four (G:Blocks 1 d z f A κ) (H:Lip 3 z) (P:PartialPrefix 3 2 d z f A)
    (I:i≠l) (J:i≠h) (K:l≠h)
    (U:matrix f 1 i A=2) (V:matrix f 1 l A=2) (W:matrix f 1 h A=1)
    (M:∀i:F,PartialPrefix 3 1 d (child z i) (f ∘ put i) A)
    (Q:∀w<3^2,f w=A→need 2 b d z w≤6):
    ∃r:F, (κ h=κ i+r*(h-i) ∧ κ h=κ l+r*(h-l)) ∧ ∃w<3^2,f w=A ∧ 4≤load 2 d r z w:=by
  have B:=G.matching H P I J K U V W M Q
  have R:0<groupSize 3 1 (f ∘ put h) A:=show 0<matrix f 1 h A by omega
  obtain ⟨x,X⟩:=card_pos.mp R
  obtain ⟨Y,C⟩:=mem_filter.mp X
  refine ⟨slopeAt κ l h,⟨(slopeAt.eq J).mp B,(slopeAt.eq K).mp rfl⟩,
    put h x,put_lt h (mem_range.mp Y),C,?_⟩
  have E:=G.ray P J.symm K.symm I (mem_range.mp Y) C (slopeAt κ l h)
  rw [U,V,slopeAt.swap κ h i,slopeAt.swap κ h l,B,amount,ite_eq_left rfl] at E
  rw [load_step H]
  omega

theorem blocks (P:PartialPrefix 3 (m+1) d z f A)
    (H:Lip 3 z) (M:∀i:F,PartialPrefix 3 m d (child z i) (f ∘ put i) A):
    ∃κ:F→F,Blocks m d z f A κ:=by
  have K (i:F):∃B:F,∀x<3^m,f (put i x)=A→tint 3 d z (put i x)=B:=by
    by_cases V:∃x<3^m,f (put i x)=A
    · obtain ⟨x,X,C⟩:=V
      refine ⟨_,fun y Y E=>Pure.z_tint (P _ (put_lt i X) C _ (put_lt i Y) E) ?_⟩
      rw [dy H,pow_succ']
      exact mul_dvd_mul_left _ (M _ _ X C _ Y E)
    exact ⟨0,fun x X C=>(V ⟨x,X,C⟩).elim⟩
  choose κ E using K
  exact ⟨κ,E⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Frost
