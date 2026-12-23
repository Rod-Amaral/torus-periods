import TorusFiveArborBranchRayFernSight
namespace Torus.Pencil.Arbor.Depth.BranchRay.Fern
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


theorem apart (H:Feasible 3 (a+2) n z)
    (P:Strong a d z f l B) (Q:Strong a d z f h C)
    (I:i≠l) (J:i≠h) (K:l≠h) (R:r≠0) (X:x<3^(a+1))
    (L:Image a d z f i l B r x 1 N U) (O:Image a d z f i h C r x 1 M V):
    Disjoint U V:=by
  apply disjoint_left.mpr
  intro q D E
  obtain ⟨y,Y,W⟩:=L.2.2 _ D
  obtain ⟨t,T,S⟩:=O.2.2 _ E
  have B₁:=packed H P Q I.symm J.symm ((mem_filter.mp (L.1 D)).2.trans_ne R) Y T X W S
  exact K (same_put B₁).symm

theorem outer (H:Feasible 3 (a+2) n z)
    (P:Strong a d z f i A) (Q:Strong a d z f l B)
    (I:i≠l) (J:i≠h) (K:l≠h) (R:r≠0) (X:Mark a (f ∘ put i) A 1 x)
    (L:Image a d z f i l B r x 1 N U) (O:Image a d z f i h C r x j M V):
    N+M≤3^a:=by
  have D:Disjoint U V:=by
    apply disjoint_left.mpr
    intro q D E
    obtain ⟨y,Y,W⟩:=L.2.2 _ D
    obtain ⟨t,T,S⟩:=O.2.2 _ E
    have B₁:=packed H P Q J K ((mem_filter.mp (L.1 D)).2.trans_ne R) X Y T.1 S.flip
      (S.flip.follow W)
    exact I (same_put B₁).symm
  rw [←L.2.1,←O.2.1,←card_union_of_disjoint D,←Chord.rays_card a r]
  exact card_le_card (union_subset L.1 O.1)

theorem second (H:Feasible 3 (a+2) n z) (T:Tint 3 (a+2) d z f)
    (P:Strong a d z f l B) (Q:Strong a d z f h C)
    (I:i≠l) (J:i≠h) (K:l≠h) (O:A≠B) (Y:A≠C) (Z:B≠C)
    (X:Mark a (f ∘ put i) A s x)
    (W:Quorum.Pack a (f ∘ put l) B 1 N) (D:Quorum.Pack a (f ∘ put h) C 1 M):
    N+M≤3^a:=by
  obtain ⟨r,R,E,F₁⟩:=Lens.different3 i l h A B C I.symm J.symm K O Y.symm Z.symm
  obtain ⟨U,L⟩:=project T (P.separated H I R X.1) I E X W
  obtain ⟨V,S⟩:=project T (Q.separated H J R X.1) J F₁ X D
  rw [←L.2.1,←S.2.1,←card_union_of_disjoint (apart H P Q I J K R X.1 L S),←Chord.rays_card a r]
  exact card_le_card (union_subset L.1 S.1)

end Torus.Pencil.Arbor.Depth.BranchRay.Fern
