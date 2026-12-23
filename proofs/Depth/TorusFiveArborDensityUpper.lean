import TorusFiveArborDensityTrace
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

theorem projected_bound (O:2<p) (J:0<a) (H:Feasible p (a+1+d+1) n z)
    (T:Tint p (a+1+d+1) (d+1) z f)
    (K:n≤heightIndex p (a+1)+2*(d+1)) (R:ρ≠0) (B:F):
    (p+1)*groupSize p (a+1+d+1) (projected f ρ) B ≤ 2*p^(a+1+d+1):=by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by have:=H.high_odd O;omega)
  rw [pow_succ',←mul_assoc]
  exact projection O J H T (by omega) (trit T H.lip) R B

theorem odd (O:2<p) (J:0<a) (H:Feasible p (a+1+d+1) (2*(a+1+d+1)+1) z)
    (T:Tint p (a+1+d+1) (d+1) z f) (R:ρ≠0) (B:F):
    (p+1)*groupSize p (a+1+d+1) (projected f ρ) B ≤ 2*p^(a+1+d+1):=by
  apply projected_bound O J H T _ R B
  have K:=odd_index (show 1<a+1 by omega) O
  omega

theorem three {g:ℕ→ZMod 3} {s:ZMod 3} (J:4≤a+1)
    (H:Feasible 3 (a+1+d+1) (2*(a+1+d+1)+2) z)
    (T:Tint 3 (a+1+d+1) (d+1) z g) (R:s≠0) (B:ZMod 3):
    2*groupSize 3 (a+1+d+1) (projected g s) B < 3^(a+1+d+1):=by
  have P:=projected_bound (by decide) (by omega) H T
    (by have:=Fuse.Arbor.ternaryLower J;omega) R B
  have Q:Odd (3^(a+1+d+1):ℕ):=Odd.pow (by decide)
  obtain ⟨u,Q⟩:=Q
  omega

end Torus.Pencil.Arbor.Depth.Density
