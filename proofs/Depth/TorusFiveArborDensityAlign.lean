import TorusFiveArborDensityFirm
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

theorem align (J:0<a) (H:Feasible p (a+1+b+1) (n+1) z)
    (T:Tint p (a+1+b+1) (d+1) z f)
    (K:n≤heightIndex p (a+1)+(d+1)+b)
    (Q:Settled p (a+1+b) (b+1) (f ∘ put i) A) (N:l≠i)
    (X:p*p^(a+1+b)<(p+1)*groupSize p (a+1+b) (f ∘ put i) A)
    (Y:p*p^(a+1+b)≤(p+1)*groupSize p (a+1+b) (f ∘ put l) B):
    B=A:=by
  by_contra E
  have P:0<groupSize p (a+1+b) (f ∘ put i) A:=by
    by_contra! L
    rw [Nat.eq_zero_of_le_zero L,mul_zero] at X
    omega
  exact threshold X Y (compare J H T K Q N E P)

theorem agree (J:0<a) (H:Feasible p (a+1+d+1) n z)
    (T:Tint p (a+1+d+1) (d+1) z f) (K:n≤heightIndex p (a+1)+2*(d+1))
    (N:l≠i)
    (X:p*p^(a+1+d)<(p+1)*groupSize p (a+1+d) (f ∘ put i) A)
    (Y:p*p^(a+1+d)≤(p+1)*groupSize p (a+1+d) (f ∘ put l) B):
    B=A:=by
  have W:=(index_le p (show 0<a+1+d+1 by omega)).trans (H.index_le (by omega))
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  exact align J H T (by omega) (trit T H.lip i A) N X Y

end Torus.Pencil.Arbor.Depth.Density
