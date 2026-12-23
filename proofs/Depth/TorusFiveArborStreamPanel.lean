import TorusFiveArborStreamLocal
namespace Torus.Pencil.Arbor.Depth.Stream
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Fuse Torus.Pencil.Fuse.Wing Torus.Pencil.Fuse.Arbor
variable {x y d a b t n j k s : ℕ} {z : ℕ→ℤ} {C:Policy 3}
local notation "F" => ZMod 3
variable {i l r h u o : ZMod 3}
open Torus.Pencil.Fuse.Envelope
variable {f:ℕ→ZMod 3} {v w m:ZMod 3}
open Torus.Pencil.Fuse.Arbor.BranchRay
variable {M:Map'} {q e A B p P Q X Y:ℕ}
variable {S:F→Fin 24}
open Torus.Pencil.Arbor.Depth.Globe
open Torus.Pencil.Arbor.Depth.BranchRay.Early
variable {m₀:ℕ}
variable {p₀:ℕ} [Fact p₀.Prime] {ρ σ:ZMod p₀} {I O:ℤ}
variable {g:ℕ→ZMod 3}
open Torus.Pencil.Arbor.Depth.Lens Torus.Pencil.Arbor.Depth.Canopy
open Torus.Pencil.Arbor.Depth.Sector
open Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Arbor.Depth.Wave
variable {c e₀ j₀ t₀ r₀:ZMod 3} {α β:F→F}

def fair (α β:F→F):Prop :=
  ∀i:F,let M:=chart α β
    let x:=beam M i (α i) 1
    let y:=beam M i (α i) 2
    if α i=β i then x≤1 ∧ y≤1 else ∀l:F,
      (0<x → beam M l (β l) 1≤x) ∧ (0<y → beam M l (β l) 2≤y)

instance (α β:F→F):Decidable (fair α β):=by unfold fair;infer_instance

set_option synthInstance.maxSize 5000
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

theorem fair_table : ∀u v w h j k:F,
    let α:=BranchRay.triple u v w
    let β:=BranchRay.triple h j k
    fair α β → ∃i:F,∀l:F,α l=u ∧ (l≠i→β l=u):=by decide +kernel

theorem fair.ordered (S:fair α β):∃i:F,∀l:F,α l=α 0 ∧ (l≠i→β l=α 0):=by
  have K:=fair_table (α 0) (α 1) (α 2) (β 0) (β 1) (β 2)
  rw [BranchRay.triple_eta,BranchRay.triple_eta] at K
  exact K S

theorem Cheap.fair (E:Cheap (a+4) b z) (H:Feasible 3 (a+5) (a+5+(b+1)) z)
    (Q:¬Quiet 3 (a+5) z) (P₁:¬Active (root 3 z)) (D:Data z α β):
    Stream.fair α β:=by
  intro i
  dsimp only
  split
  next I=>
    have Z:=E.modest.live H Q P₁ i
    exact ⟨D.solid H P₁ Z I one_ne_zero,D.solid H P₁ Z I (by decide)⟩
  next I=>
    intro l
    have V:0<chart α β l (β l):=by simp [chart,count]
    exact ⟨fun G=>E.paid H D P₁ I one_ne_zero G V,fun G=>E.paid H D P₁ I (by decide) G V⟩

end Torus.Pencil.Arbor.Depth.Stream
