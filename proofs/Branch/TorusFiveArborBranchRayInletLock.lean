import TorusFiveArborBranchRayInletFull
namespace Torus.Pencil.Arbor.Depth.BranchRay.Inlet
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
open Torus.Pencil.Arbor.Depth.Confluence
open Torus.Pencil.Arbor.Depth.BranchRay.Gate
open Torus.Pencil.Arbor.Depth.BranchRay.Gulf
open Torus.Pencil.Arbor.Depth.BranchRay.Glade
open Torus.Pencil.Arbor.Depth.BranchRay.Grotto
variable {δ:ℕ}
open Torus.Pencil.Arbor.Depth.BranchRay.Gale
open Torus.Pencil.Arbor.Depth.BranchRay.Guyot
open Torus.Pencil.Arbor.Depth.Reciprocal
open Torus.Pencil.Arbor.Depth.BranchRay.Harbor
open Torus.Pencil.Arbor.Depth.BranchRay.Haven
open Torus.Pencil.Arbor.Depth.BranchRay.Peak
open Torus.Pencil.Arbor.Depth.BranchRay.Horizon

def Packed (g:ℕ→F) (A:F):Prop:=∀i h:F,matrix (g ∘ put i) 1 h A=0 ∨ matrix (g ∘ put i) 1 h A=3

theorem packed (G:Cup 2 3 3 5 z f) (S:Solid 3 3 (f ∘ put i) A) (I:i≠l) (U:A≠B)
    (E:matrix f 3 l B=9):Packed (f ∘ put l) B:=by
  let V:=Reciprocal.painted 3 l f B
  have P:∀x∈V,x<3^4:=fun _ X=>(Reciprocal.row_mem.mp (mem_filter.mp X).1).1
  have M:V.card=9:=by
    unfold V Reciprocal.painted Reciprocal.row
    rw [filter_image,card_image_of_injective _ (put_injective l)]
    exact E
  have Y:Reciprocal.coverage 3 3 V*3^(4-3)≤V.card:=by
    have :=Inlet.bound G S I U E
    unfold V at *
    omega
  intro o h
  by_cases J:matrix ((f ∘ put l) ∘ put o) 1 h B=0
  · exact .inl J
  obtain ⟨x,X,D⟩:=Wave.present_iff.mpr (Nat.pos_of_ne_zero J)
  have W:put l (put o (put h x))∈V:=
    mem_filter.mpr ⟨Reciprocal.row_mem.mpr ⟨put_lt l (put_lt o (put_lt h X)),put_cast _ _⟩,D⟩
  have F₁:Solid 3 1 (((f ∘ put l) ∘ put o) ∘ put h) B:=by
    intro y L
    have H₀:put l (put o (put h y))∈V:=by
      apply coverage_full (k:=3) (by decide:3≤4) P Y W (put_lt l (put_lt o (put_lt h L)))
      rw [dx,dx,dx]
      simp only [←mul_assoc]
      exact dvd_mul_right _ _
    exact (mem_filter.mp H₀).2
  exact .inr (full_size F₁)

theorem pack_zero (Z:groupSize 3 3 g A=0):Packed g A:=by
  intro i h
  left
  by_contra W
  obtain ⟨x,X,D⟩:=Wave.present_iff.mpr (Nat.pos_of_ne_zero W)
  have V:0<groupSize 3 3 g A:=Wave.present_iff.mp ⟨_,put_lt i (put_lt h X),D⟩
  omega

theorem pack_three (U:A≠B) (V:A≠C) (Y:B≠C) (K:Packed g B) (L:Packed g C):
    ∀u:F,Packed g u:=by
  intro u
  rcases (show ∀a b c d:F,a≠b → a≠c → b≠c → d=a ∨ d=b ∨ d=c by decide)
    A B C u U V Y with rfl|rfl|rfl
  · intro j h
    have :=Ferry.total (g ∘ put j) 1 h U V Y
    have :=K j h
    have :=L j h
    omega
  · exact K
  exact L
end Torus.Pencil.Arbor.Depth.BranchRay.Inlet
