import TorusFiveArborDensityAlign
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

omit [Fact p.Prime] in
theorem combined (O:2<p) (V:x≤u) (M:y≤x)
    (Z:p*x+y≤p*u ∨ p*x+4*y≤(p+2)*u):
    (p+1)*(x+y)≤2*p*u:=by
  rcases Z with L|L
  · have K:=Nat.mul_le_mul_right (x-y) (show 1≤p by omega)
    rw [Nat.one_mul,Nat.mul_sub] at K
    have H:=Nat.mul_le_mul_left p M
    have E:=Nat.sub_add_cancel M
    have G:=Nat.sub_add_cancel H
    nlinarith only [K,E,G,L]
  by_cases P:p=3
  · rw [P] at L ⊢
    omega
  have E:4*x+p*y≤p*x+4*y:=by
    have R:=Nat.mul_le_mul_left (p-4) M
    have T:p-4+4=p:=by omega
    nlinarith only [R,congrArg (fun u:ℕ=>u*x) T,congrArg (fun u:ℕ=>u*y) T]
  have K:=Nat.mul_le_mul_left (p+1) (show (p+4)*(x+y)≤2*((p+2)*u) by nlinarith only [E,L])
  have D:=Nat.mul_le_mul_right u (show 2≤p by omega)
  suffices (p+4)*((p+1)*(x+y)) ≤ (p+4)*(2*p*u) from Nat.le_of_mul_le_mul_left this (by omega)
  nlinarith only [K,D]

end Torus.Pencil.Arbor.Depth.Density
