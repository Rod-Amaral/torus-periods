import TorusFiveArborBranchRayFernShare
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


theorem Image.avoid (H:Feasible 3 (a+2) n z)
    (I:i≠l) (R:r≠0) (X:x<3^(a+1))
    (L:Image a d z f i l B r x 1 N U) (E:q∈U) (Y:y<3^(a+1)):
    ¬partner 3 (a+1) d q (child z i) x y:=by
  obtain ⟨w,W,D⟩:=L.2.2 _ E
  have K:Reciprocal.Block 3 1 (a+1) (put i) z (child z i):=
    (Reciprocal.Block.same 3 (a+1) (child z i)).prepend H.lip
  have V:Free 3 (1+(a+1)) (3^n) z:=by rw [show 1+(a+1)=a+2 by omega];exact H.free
  have W₁:put l w<3^(1+(a+1)):=by
    rw [show 1+(a+1)=a+2 by omega];exact put_lt _ W.1
  exact Reciprocal.no_overlap V K (by decide) (by omega)
    ((mem_filter.mp (L.1 E)).2.trans_ne R) X Y W₁ (exact_edge I.symm _ _) D

theorem unused (H:Feasible 3 (a+2) n z)
    (I:i≠l) (J:i≠h) (R:r≠0) (X:x<3^(a+1))
    (L:Image a d z f i l B r x 1 N U) (O:Image a d z f i h C r x 1 M V)
    (D:U∪V=Chord.rays a r) (Y:y<3^(a+1)):
    wt (a+1) d r ((y:ℤ)-x) (child z i y-child z i x)=0:=by
  have E:=charged X Y d r (child z i)
  apply Nat.eq_zero_of_le_zero (E.trans (le_of_eq ?_))
  apply sum_eq_zero
  intro t T
  apply ite_eq_right
  have K:put r t∈U∪V:=by
    rw [D]
    exact mem_filter.mpr ⟨mem_range.mpr (put_lt r (mem_range.mp T)),put_cast _ _⟩
  rcases mem_union.mp K with W|W
  · exact L.avoid H I R X W Y
  exact O.avoid H J R X W Y

theorem silent (H:Feasible 3 (a+2) n z) (T:Tint 3 (a+2) d z f)
    (P:Strong a d z f l B) (Q:Strong a d z f h C)
    (I:i≠l) (J:i≠h) (K:l≠h) (R:r≠0) (E:B-A=r*(l-i)) (F₁:C-A=r*(h-i))
    (X:Mark a (f ∘ put i) A s x)
    (W:Quorum.Pack a (f ∘ put l) B 1 N) (D:Quorum.Pack a (f ∘ put h) C 1 M)
    (Z:N+M=3^a) (Y:y<3^(a+1)):
    wt (a+1) d r ((y:ℤ)-x) (child z i y-child z i x)=0:=by
  obtain ⟨U,L⟩:=project T (P.separated H I R X.1) I E X W
  obtain ⟨V,S⟩:=project T (Q.separated H J R X.1) J F₁ X D
  have B₁:U∪V=Chord.rays a r:=by
    apply eq_of_subset_of_card_le (union_subset L.1 S.1)
    rw [card_union_of_disjoint (apart H P Q I J K R X.1 L S),Chord.rays_card,L.2.1,S.2.1,Z]
  exact unused H I J R X.1 L S B₁ Y

end Torus.Pencil.Arbor.Depth.BranchRay.Fern
