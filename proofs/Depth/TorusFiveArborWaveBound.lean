import TorusFiveArborWaveStrict
namespace Torus.Pencil.Arbor.Depth.Wave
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

theorem minimal_27 (H:Feasible 3 3 7 z):∃x<27,19≤waste 3 3 3 z x:=by
  by_contra! R
  apply Globe.no_seven H
  exact minimum_valid (a:=2) (b:=3) H (fun x X=>Nat.le_of_lt_succ (R x X))

theorem short81 (H:Feasible 3 4 (4+(b+1)) z):∃x<81,49≤waste 3 4 b z x:=by
  induction b generalizing z with
  | zero=>have:=supported (a:=1) H;omega
  | succ b ih=>
    by_cases Q:Quiet 3 4 z
    · obtain ⟨x,X,W⟩:=ih (H.cut Q)
      exact ⟨x,X,W.trans (waste_shift H.lip Q X b)⟩
    by_contra! R
    exact veto H Q (fun x X=>Nat.le_of_lt_succ (R x X))

theorem width_all (H:Feasible 3 (a+4) (a+4+(b+1)) z):
    ∃x<3^(a+4),49*3^a≤waste 3 (a+4) b z x:=by
  induction a generalizing z with
  | zero=>simpa using short81 H
  | succ a ih=>
    rw [show a+1+4+(b+1)=a+4+(b+1)+1 by omega] at H
    obtain ⟨x,X,W⟩:=ih (H.restrict 0)
    refine ⟨put (0:F) x,put_lt 0 X,?_⟩
    rw [pow_succ',mul_left_comm]
    exact (Nat.mul_le_mul_left 3 W).trans (waste_branch H.lip 0 (a+4) b x)

end Torus.Pencil.Arbor.Depth.Wave
