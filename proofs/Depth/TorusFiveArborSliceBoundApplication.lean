import TorusFiveArborSliceBoundIntervals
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

theorem three_low (H:Feasible 3 m (2*m+2) z)
    (D:0<d) (V:d+4≤m) {s:ZMod 3} (R:s≠0) (c:ℤ):
    2*hits 3 m d z s c<3^m:=by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_succ_of_ne_zero D.ne'
  obtain ⟨a,J,rfl⟩:∃a:ℕ,4≤a+1 ∧ m=a+1+d+1:=⟨m-d-2,by omega,by omega⟩
  have K:=SliceBound.limit (by decide) (by omega) H
    (by have:=Fuse.Arbor.ternaryLower J;omega) R c
  change (3+1)*hits 3 (a+1+d+1) d.succ z s c < 2*3^(a+1+d+1) at K
  omega

theorem three (H:Feasible 3 m (2*m+2) z) (M:5≤m)
    (L:Active (root 3 z)) (D:0<d) (V:d<m) {s:ZMod 3} (R:s≠0) (c:ℤ):
    2*hits 3 m d z s c<3^m:=by
  by_cases K:2≤d
  · have:=upper (by decide) H L K V R c
    omega
  exact three_low H D (by omega) R c

theorem fiveLevels729 (H:Feasible 3 6 14 z) (L:Active (root 3 z))
    (D:0<d) (V:d≤5) {s:ZMod 3} (R:s≠0) (c:ℤ):hits 3 6 d z s c≤364:=by
  have K:=three (m:=6) H (by decide) L D (by omega) R c
  omega

end Torus.Pencil.Arbor.Depth.SliceBound
