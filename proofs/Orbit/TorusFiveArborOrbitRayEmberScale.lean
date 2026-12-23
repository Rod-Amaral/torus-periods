import TorusFiveArborOrbitRayEmberGreedy
namespace Torus.Duplex.Dusk
open Finset Ridge.Rivulet
open scoped Classical
noncomputable section
variable {q h n:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

theorem scale (N:5≤n):5*n≤2^n ∧ 12*(5*n)^5<8*2^(5*n):=by
  induction n,N using Nat.le_induction with
  | base=> decide
  | succ n H ih=>
    have I:5*(n+1)≤2*(5*n):=by omega
    constructor
    · rw [pow_succ];omega
    have V:=Nat.pow_le_pow_left I 5
    rw [mul_pow 2,mul_add 5 n 1,mul_one] at V
    rw [mul_add,mul_one,pow_add]
    omega

theorem cost_upper (H:1≤h):2*(cost h+1)≤12*h^5:=by
  have E:h^2≤h^5:=Nat.pow_le_pow_right H (by decide)
  have V:1≤h^2:=by simpa using Nat.pow_le_pow_right H (by decide:0≤2)
  unfold cost
  nlinarith only [E,V]

theorem affordable (N:5≤n):threshold (5*n-1)<2^(20*n):=by
  have L:=Nat.pow_le_pow_left (Nat.sub_le (5*n) 1) 5
  have K:=cost_upper (show 1≤5*n-1 by omega)
  have J:2*(cost (5*n-1)+1)<8*2^(5*n):=by have :=(scale N).2;omega
  unfold threshold
  apply lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left J (show 0<8^(5*n-1) by positivity))
  rw [←mul_assoc,←pow_succ,Nat.sub_add_cancel (show 1≤5*n by omega),
    show (8:ℕ)=2^3 by decide,←pow_mul,←pow_add]
  congr 1
  omega

end
end Torus.Duplex.Dusk
