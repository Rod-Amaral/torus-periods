import TorusFiveArborStreamData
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

def ceilings (M:Map') (p q:ℕ):Prop :=
  ∀i u:F,0<M i u→beam M i u 1≤p ∧ beam M i u 2≤q

instance (M:Map') (p q:ℕ):Decidable (ceilings M p q):=by unfold ceilings;infer_instance

def divided (α β:F→F):Prop :=
  (∀i:F,α i≠β i) ∧ (∀i u:F,0<chart α β i u→∀r:F,r≠0→
    0<beam (chart α β) i u r ∧ beam (chart α β) i u r≤2) ∧
  ∀r:F,r≠0→∃i u:F,0<chart α β i u ∧ beam (chart α β) i u r=2

instance (α β:F→F):Decidable (divided α β):=by unfold divided;infer_instance

set_option synthInstance.maxSize 5000
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

theorem data_cases : ∀u v w h j k:F,
    let α:=BranchRay.triple u v w
    let β:=BranchRay.triple h j k
    (ceilings (chart α β) 2 3 ∨ ceilings (chart α β) 3 2) →
      (∀i:F,α i=α 0 ∧ α i=β i) ∨ divided α β:=by decide +kernel

theorem either (H:ceilings (chart α β) 2 3 ∨ ceilings (chart α β) 3 2):
    (∀i:F,α i=α 0 ∧ α i=β i) ∨ divided α β:=by
  have K:=data_cases (α 0) (α 1) (α 2) (β 0) (β 1) (β 2)
  rw [BranchRay.triple_eta,BranchRay.triple_eta] at K
  exact K H

end Torus.Pencil.Arbor.Depth.Stream
