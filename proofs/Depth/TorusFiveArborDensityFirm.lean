import TorusFiveArborDensityLaw
namespace Torus.Pencil.Arbor.Depth.Density
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a d b x y k n t u m j q r e v w : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l h ρ σ A B : ZMod p}
variable {f : ℕ → ZMod p}
local notation "F" => ZMod p
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Torus.Chain.Canopy.Last

theorem compare (J:0<a) (H:Feasible p (a+1+b+1) (n+1) z)
    (T:Tint p (a+1+b+1) (d+1) z f)
    (K:n≤heightIndex p (a+1)+(d+1)+b)
    (Q:Settled p (a+1+b) (b+1) (f ∘ put i) A) (N:l≠i) (E:B≠A)
    (Y:0<groupSize p (a+1+b) (f ∘ put i) A):
    p*groupSize p (a+1+b) (f ∘ put i) A + groupSize p (a+1+b) (f ∘ put l) B ≤ p*p^(a+1+b) ∨
    p*groupSize p (a+1+b) (f ∘ put i) A + 4*groupSize p (a+1+b) (f ∘ put l) B ≤ (p+2)*p^(a+1+b):=by
  have R:=div_ne_zero (sub_ne_zero.mpr E) (sub_ne_zero.mpr N)
  have V:=member N (A:=A) (B:=B) (div_mul_cancel₀ _ (sub_ne_zero.mpr N)).symm f (a+1+b)
  rcases line J H T K Q R Y with L|L <;> omega

theorem threshold (X:p*u<(p+1)*x) (Y:p*u≤(p+1)*y)
    (Z:p*x+y≤p*u ∨ p*x+4*y≤(p+2)*u):False:=by
  have R:=Nat.mul_lt_mul_of_pos_left X (prime p).pos
  have K:=Nat.mul_le_mul_right u (prime p).two_le
  rcases Z with L|L
  · have D:=Nat.mul_le_mul_left (p+1) L
    nlinarith only [R,Y,D]
  have D:=Nat.mul_le_mul_left (p+1) L
  nlinarith only [R,Y,D,K]

end Torus.Pencil.Arbor.Depth.Density
