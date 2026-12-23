import TorusFiveArborBranchRayRimeLine
namespace Torus.Pencil.Arbor.Depth.BranchRay.Rime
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

theorem pure_minor (G:Deviant z f A n)
    (I:i≠l) (J:i≠h) (K:l≠h) (O:A≠B) (Y:A≠C) (Z:B≠C)
    (F₁:matrix f 2 l B=3) (F₂:matrix f 2 h C=3):
    PartialPrefix 3 2 3 (child z l) (f ∘ put l) B:=by
  have E₁:matrix f 2 i A=6:=G.openTips.level G.full i
  have E₂:matrix f 2 h A=6:=G.openTips.level G.full h
  have M:0<matrix f 2 i C:=by
    have :=G.minority Y
    rw [Duet.sizes,Braid.row _ I J K] at this
    have L:matrix f 2 l A=6:=G.openTips.level G.full l
    have D:=sum3labels (f ∘ put l) 2 O Y Z
    unfold matrix at *
    norm_num only [Nat.reducePow] at D
    omega
  have U₁:=G.good.high_odd (by decide)
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  have H:=G.good.restrict l
  obtain ⟨o,U,_⟩:=Canopy.fullest 1 (f ∘ put l) B
  have N:0<matrix (f ∘ put l) 1 o B:=by
    unfold matrix at *
    norm_num only [Nat.reduceAdd,Nat.reduceMul,Nat.reducePow] at U
    omega
  have S:PartialPrefix 3 1 2 (child (child z l) o) ((f ∘ put l) ∘ put o) B:=by
    intro x X C y Y D
    have V:=G.openTips.spots G.full l O.symm o
    unfold matrix groupSize at V
    have E:=card_le_one.mp V _ (mem_filter.mpr ⟨mem_range.mpr X,C⟩)
      _ (mem_filter.mpr ⟨mem_range.mpr Y,D⟩)
    rw [E,sub_self];exact dvd_zero _
  apply Peak.gather H.lip (agree_digit (G.color.down G.good.lip l) B) S N
  intro r R x X D
  have W:=Peak.limit G.good G.color (i:=l) (A:=B) R X D
  rw [rays_ext _ I.symm K J] at W
  have L:B+r*(i-l)=A ∧ B+r*(h-l)=C ∨ B+r*(i-l)=C ∧ B+r*(h-l)=A:=by
    exact (show ∀i l h A B C r:F,i≠l → i≠h → l≠h → A≠B → A≠C → B≠C → r≠0 →
      B+r*(i-l)=A ∧ B+r*(h-l)=C ∨ B+r*(i-l)=C ∧ B+r*(h-l)=A by decide +kernel)
      i l h A B C r I J K O Y Z R
  change _<matrix (f ∘ put l) 1 o B
  rcases L with ⟨L₁,L₂⟩|⟨L₁,L₂⟩ <;>rw [L₁,L₂] at W <;>
    norm_num only [Nat.reducePow,Nat.reduceAdd] at W ⊢ <;>omega

end Torus.Pencil.Arbor.Depth.BranchRay.Rime
