import TorusFivePivotScale
import TorusFivePivotMoment
namespace Torus.Mirror.Pivot
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}


def rate (d:ℕ) := 100000000*d

def bound (d:ℕ) := max (41*(rate d)^2) ((32*d^2)^2)

theorem basic (d:ℕ) : 100*d^2≤bound d :=by
  apply le_trans _ (le_max_left _ _)
  unfold rate
  nlinarith only [sq_nonneg d]

omit [Fact p.Prime] in
theorem budget (hd:0<d) (big:bound d≤p) (many:p≤d*n) :
    ∃e:ℕ,0<e ∧ n*(5*p)+2*(rate d*p)≤rate d*e^2 ∧ 512*(2*(4*(e+2))+2)<n:=by
  have huge:41*(rate d)^2≤p:=(max_le_iff.mp big).1
  unfold rate at *
  have wide:410000000000000000*d≤n:=by
    apply Nat.le_of_mul_le_mul_left _ hd
    nlinarith only [huge,many]
  have low:410000000000000000≤n:=by omega
  let e:=n/4200
  have f:n≤4300*e:=by unfold e;omega
  refine ⟨e,by unfold e;omega,?_,by unfold e;omega⟩
  apply Nat.le_of_mul_le_mul_left _ (by decide:0<4300^2)
  nlinarith only [Nat.mul_le_mul_left n many,Nat.mul_le_mul_left d many,
    Nat.mul_le_mul_left d (Nat.pow_le_pow_left f 2),
    Nat.mul_le_mul_left d (Nat.mul_le_mul_right n wide),Nat.zero_le (d*n^2)]

#print axioms budget

end
end Torus.Mirror.Pivot
