import TorusFiveArborSpillMass
namespace Torus.Pencil.Arbor.Depth.Spill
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
open Torus.Pencil.Arbor.Depth.Stream

theorem quiet_blank (L:Lip 3 z) (Q:Quiet 3 a z)
    (Q':Quiet 3 a (Torus.Tree.cut 3 a z)) (X:x<3^a)
    {w:ℕ×F} (W:w∈basic):load a w.1 w.2 z x=0:=by
  simp only [basic,mem_insert,mem_singleton] at W
  rcases W with rfl|rfl|rfl|rfl
  · exact Q x X _ (mem_units.mpr (by decide))
  · exact Q x X _ (mem_units.mpr (by decide))
  · exact (shift_load L Q 0 _ X).trans (Q' x X _ (mem_units.mpr (by decide)))
  exact (shift_load L Q 0 _ X).trans (Q' x X _ (mem_units.mpr (by decide)))

theorem must_fill (H:Feasible 3 (a+1) n z) (Q:¬Quiet 3 (a+1) z) (R:r≠0):
    ∃x<3^(a+1),load (a+1) 0 r z x=3^a:=by
  by_contra! L
  exact Q (spare H.lip (limited H.free) R (fun x X=>
    (load_any (d:=0) H.free X R).lt_of_ne (L x X)))

theorem principal (H:Feasible 3 (a+1) n z) (Q:¬Quiet 3 (a+1) z)
    (P₁:¬Active (root 3 z)) (X:x<3^(a+1)):
    10*3^a ≤ 3*(∑w∈basic,load (a+1) w.1 w.2 z x) +
      3*(∑w∈basic,gap (a+1) w.1 w.2 z x):=by
  have E (r:F) (R:r≠0):3^a≤load (a+1) 0 r z x+gap (a+1) 0 r z x:=by
    obtain ⟨y,Y,U⟩:=must_fill H Q R
    exact U.ge.trans (le_gap Y (by simp) r)
  have V (r:F) (R:r≠0):2*3^a≤3*(load (a+1) 1 r z x+gap (a+1) 1 r z x):=by
    obtain ⟨y,Y,U⟩:=Stream.floor H P₁ Q R
    exact U.trans (Nat.mul_le_mul_left _ (le_gap Y (Stream.first H.lip P₁ x X y Y) r))
  have A₁:=E 1 one_ne_zero
  have A₂:=E 2 (by decide)
  have B₁:=V 1 one_ne_zero
  have B₂:=V 2 (by decide)
  rw [basic_cost (fun d s=>load (a+1) d s z x),basic_cost (fun d s=>gap (a+1) d s z x)]
  omega

end Torus.Pencil.Arbor.Depth.Spill
