import TorusFiveArborBranchRayGlassStairs
namespace Torus.Pencil.Arbor.Depth.BranchRay.Glass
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

theorem covers (D:9<matrix f 3 l B):
    2≤Reciprocal.coverage 3 2 (Reciprocal.painted 3 l f B):=by
  let V:=Reciprocal.painted 3 l f B
  have E:V.card=matrix f 3 l B:=by
    unfold V Reciprocal.painted Reciprocal.row
    rw [filter_image,card_image_of_injective _ (put_injective l)]
    rfl
  by_contra! L
  obtain ⟨x,X⟩:=card_pos.mp (show 0<V.card by omega)
  have K:(V.image (fun w=>w%3^2)).card≤1:=Nat.le_of_lt_succ L
  have F₁:V⊆(range (3^4)).filter (fun y:ℕ=>(↑(3:ℕ):ℤ)^2∣(y:ℤ)-x):=by
    intro y Y
    refine mem_filter.mpr ⟨mem_range.mpr (Reciprocal.row_mem.mp (mem_filter.mp Y).1).1,?_⟩
    rw [←Nat.cast_pow,←Nat.modEq_iff_dvd]
    exact card_le_one.mp K _ (mem_image_of_mem _ X) _ (mem_image_of_mem _ Y)
  have M:=card_le_card F₁
  rw [Tree.residue_size (by decide:2≤4)] at M
  omega

theorem clear_sum {a b c:ℕ} (X:a+b+c=9) (E:4≤a)
    (F₁:0<b→4≤b) (G:0<c→4≤c) (W:(b:F)=c):a=9:=by
  rw [←Int.cast_natCast b,←Int.cast_natCast c,←sub_eq_zero,←Int.cast_sub,
    ZMod.intCast_zmod_eq_zero_iff_dvd] at W
  norm_num only [Nat.cast_ofNat] at W
  omega

theorem core (G:Cup 2 4 2 7 z f)
    (S:Solid 3 3 (f ∘ put i) A) (I:i≠l) (K:B-A=r*(l-i)) (R:r≠0)
    (P:9<matrix f 3 l B) (E:Tint 3 3 2 (child z i) g)
    (W:0<matrix g 2 o α):matrix g 2 o α=9:=by
  have D:=congruent G.good G.tint S I K R (by norm_num only [Nat.reduceAdd];omega) E (by decide) (covers P) W
  have J:9<Matrix.rays (matrix f 3) i A r:=by
    obtain ⟨h,J,L⟩:=Torus.Pencil.Trio.other I
    rw [rays_ext _ I L.symm J.symm,show A+r*(l-i)=B by rw [←K];ring]
    omega
  have V (t u:F) (Y:0<matrix g 2 t u):4≤matrix g 2 t u:=by
    have :=cell_cost G.good G.tint S R (by norm_num only [Nat.reduceAdd];omega) E Y
    norm_num only [Nat.reduceAdd] at this
    omega
  apply clear_sum _ (V _ _ W) (V _ _) (V _ _) D
  have :=line_eq G.good G.tint S R (by norm_num only [Nat.reduceAdd];omega) E o α
  rw [Matrix.rays] at this
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Glass
