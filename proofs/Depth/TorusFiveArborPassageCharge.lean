import TorusFiveArborBranchRayFrostlineConclusion
namespace Torus.Pencil.Arbor.Depth.Passage
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a d b x y k n t u m j q r e v w : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l h ρ σ A B : ZMod p}
variable {f g : ℕ → ZMod p}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Torus.Chain.Canopy.Last
open Torus.Pencil.Arbor.Depth.BranchRay
open Torus.Pencil.Arbor.Depth.BranchRay.Flow
open Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Arbor.Depth.Jetty
local notation "F" => ZMod 3
variable {M:ℕ}

theorem charge (L:Lip p z) (P:Prefix p (m+1) d z)
    (X:x<p^m) (i:ZMod p) (b:ℕ):
    (p-1)*p^m+p*Flow.need p m (b+1) d (child z i) x≤
      Flow.need p (m+1) (b+1) d z (put i x):=
  (Nat.add_le_add_right (Flow.crossing P i X (b+1)) _).trans (Flow.late L i m x (b+1) d)

theorem descend (W:Flow.Budget p (m+1) (b+1) d (M+(p-1)) z)
    (L:Lip p z) (P:Prefix p (m+2) d z) (i:ZMod p):
    Flow.Budget p m (b+1) d M (child z i):=by
  intro x X
  have K:=(charge L P X i b).trans (W _ (put_lt i X))
  rw [add_mul] at K
  have U:p*Flow.need p (m+1) (b+1) d (child z i) x≤M*p^(m+1):=by omega
  rw [pow_succ',mul_left_comm M] at U
  exact Nat.le_of_mul_le_mul_left U (prime p).pos

end Torus.Pencil.Arbor.Depth.Passage
