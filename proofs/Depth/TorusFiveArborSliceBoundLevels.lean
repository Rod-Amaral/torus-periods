import TorusFiveArborSliceBoundRound
namespace Torus.Pencil.Arbor.Depth.SliceBound
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a d b x y k n t u m j q r e v w : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l h ρ σ A B : ZMod p}
variable {f : ℕ → ZMod p}
local notation "F" => ZMod p
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Torus.Chain.Canopy.Last
open Torus.Pencil.Arbor.Depth.Density
variable {c t₀:ℤ}

theorem tier (H:Feasible 3 (a+d) (2*(a+d)+2) z) (M:5≤a+d)
    (L:Active (root 3 z)) (D:0<d) (V:0<a) {s:ZMod 3} (R:s≠0) (c:ℤ):
    2*hits 3 (a+d) d z s c+3^a≤3^(a+d):=by
  obtain ⟨k,E⟩:=chunk H L D s c
  have B:=three H M L D (by omega) R c
  rw [E,pow_add,mul_left_comm] at B
  have T:2*k<3^d:=Nat.lt_of_mul_lt_mul_left B
  rw [E,pow_add,mul_left_comm,←Nat.mul_succ]
  exact Nat.mul_le_mul_left _ T

theorem levels729 (H:Feasible 3 6 14 z) (L:Active (root 3 z))
    {s:ZMod 3} (R:s≠0) (c:ℤ):
    hits 3 6 1 z s c≤243 ∧ hits 3 6 2 z s c≤324 ∧ hits 3 6 3 z s c≤351 ∧
    hits 3 6 4 z s c≤360 ∧ hits 3 6 5 z s c≤363:=by
  have B1:=tier (a:=5) (d:=1) H (by decide) L (by decide) (by decide) R c
  have B2:=tier (a:=4) (d:=2) H (by decide) L (by decide) (by decide) R c
  have B3:=tier (a:=3) (d:=3) H (by decide) L (by decide) (by decide) R c
  have B4:=tier (a:=2) (d:=4) H (by decide) L (by decide) (by decide) R c
  have B5:=tier (a:=1) (d:=5) H (by decide) L (by decide) (by decide) R c
  norm_num only [Nat.reduceAdd,Nat.reducePow] at *
  omega

end Torus.Pencil.Arbor.Depth.SliceBound
