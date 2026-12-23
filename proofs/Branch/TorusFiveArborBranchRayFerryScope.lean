import TorusFiveArborBranchRayFerryQuiet
namespace Torus.Pencil.Arbor.Depth.BranchRay.Ferry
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

/-! A solid group of nine takes up a whole residue of the slope relative
to each exterior point. Separate slope residues must then be used by
two other rows meeting along the same direction. -/

noncomputable def scope (z:ℕ→ℤ) (f:ℕ→F) (x:ℕ) (l B r:F):Finset ℕ:=
  (Chord.rays 1 r).filter fun q=>∃y<3^3,f (put l y)=B ∧ Chord.Near 2 2 q z x (put l y)

theorem Stage.block (G:Stage z f) (W:Orchard.Mixed 3 f)
    (S:Solid 3 2 ((f ∘ put i) ∘ put o) A)
    (I:i≠l) (J:i≠h) (K:l≠h) (R:(q:F)≠0)
    (Y:y<3^3) (V:v<3^3)
    (E:Chord.Near 2 2 q z (put i (put o 0)) (put l y))
    (D:Chord.Near 2 2 q z (put i (put o 0)) (put h v)):False:=by
  let U:=((range (3^2)).image (put i ∘ put o))
  have L:#U=9:=by
    rw [show U=_ from rfl,card_image_of_injective _
      ((put_injective i).comp (put_injective o)),card_range]
    decide
  have P:put h v∉U:=by
    intro N
    obtain ⟨w,_,P⟩:=mem_image.mp N
    change put i (put o w)=put h v at P
    exact J (by simpa only [put_cast] using congrArg (fun x:ℕ=>(x:F)) P)
  have B:#(insert (put h v) U)≤3^(4-2):=by
    apply Refract.volume (d:=2) (by decide) (by decide) G.good (put_lt l Y) R
    intro w M
    rcases mem_insert.mp M with rfl|M
    · exact ⟨put_lt _ V,Chord.exact_edge K.symm _ _,E.flip.follow D⟩
    obtain ⟨t,Z,rfl⟩:=mem_image.mp M
    have X:=mem_range.mp Z
    refine ⟨put_lt i (put_lt o X),Chord.exact_edge I _ _,E.flip.follow (Near.of_shared ?_ ?_)⟩
    · simp only [Function.comp_apply,dx]
      rw [pow_succ',pow_one,←mul_assoc]
      exact dvd_mul_right _ _
    have N:=(G.deep W S).decide_more (by decide)
      ((G.good.restrict i).restrict o) 0 0 (by decide) t X (by simp)
    simp only [Function.comp_apply,dy G.good.lip,dy (G.good.restrict i).lip]
    norm_num only [Nat.reduceAdd,Nat.reducePow,Nat.cast_ofNat,localz] at N ⊢
    omega
  rw [card_insert_of_notMem P,L] at B
  exact (by decide:¬9+1≤3^(4-2)) B

theorem Stage.split (G:Stage z f) (W:Orchard.Mixed 3 f)
    (S:Solid 3 2 ((f ∘ put i) ∘ put o) A)
    (I:i≠l) (J:i≠h) (K:l≠h) (R:r≠0) (B C:F):
    #(scope z f (put i (put o 0)) l B r)+#(scope z f (put i (put o 0)) h C r)≤3:=by
  have P:Disjoint (scope z f (put i (put o 0)) l B r)
      (scope z f (put i (put o 0)) h C r):=by
    apply disjoint_left.mpr
    intro q X Y
    obtain ⟨U,y,L,_,E⟩:=mem_filter.mp X
    obtain ⟨_,v,M,_,D⟩:=mem_filter.mp Y
    exact G.block W S I J K (by rw [(mem_filter.mp U).2];exact R) L M E D
  rw [←card_union_of_disjoint P]
  exact (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans
    (by rw [rays_card];decide)

end Torus.Pencil.Arbor.Depth.BranchRay.Ferry
