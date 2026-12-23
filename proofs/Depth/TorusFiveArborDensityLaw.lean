import TorusFiveArborDensityLine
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

theorem line (J:0<a) (H:Feasible p (a+1+b+1) (n+1) z)
    (T:Tint p (a+1+b+1) (d+1) z f)
    (K:n≤heightIndex p (a+1)+(d+1)+b)
    (Q:Settled p (a+1+b) (b+1) (f ∘ put i) A) (R:ρ≠0)
    (Y:0<groupSize p (a+1+b) (f ∘ put i) A):
    p*groupSize p (a+1+b) (f ∘ put i) A + outside (a+1+b) f i A ρ ≤ p*p^(a+1+b) ∨
    p*groupSize p (a+1+b) (f ∘ put i) A + 4*outside (a+1+b) f i A ρ ≤ (p+2)*p^(a+1+b):=by
  have P:PartialPrefix p (a+1+b) (d+1) (child z i) (f ∘ put i) A:=by
    intro x X C y V E
    exact ((T.down H.lip i).diff X V).mp (C.trans E.symm)
  apply price J (H.restrict i) K P Q R Y
  intro x X C
  have L:=load_any (d:=d+1) H.free (put_lt i X) R
  rw [load_step H.lip] at L
  exact le_trans (Nat.add_le_add_right (below T X (i:=i) C ρ) _) L

end Torus.Pencil.Arbor.Depth.Density
