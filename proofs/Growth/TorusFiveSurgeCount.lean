import TorusFiveSurgeFactor
import TorusFiveSurgeReserve
namespace Torus.Distribution.Surge
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a u x b h s H X P Z:ℕ} {S T:Finset ℕ}

theorem supply_count (ph:0<H) (z:Stock H u Y k S) (yp:Y≤P)
    (threshold:32≤P) (size:4*P^2*Y^k≤X) (le:X≤scaleTop (t+1)) :
    u^k*X ≤ 16^k*k.factorial*32^(t+2)*(tray Y P k S X).card:=by
  induction k generalizing X S with
  | zero =>
    simp only [pow_zero,mul_one] at size
    simp only [pow_zero,Nat.factorial_zero,one_mul]
    exact leaf threshold size le Y S
  | succ k ih =>
    let C:=16^k*k.factorial*32^(t+2)
    have room:Y≤X:=(Nat.le_pow (Nat.succ_pos k)).trans
      ((Nat.le_mul_of_pos_left _ (by positivity:0<4*P^2)).trans size)
    have layer (q:ℕ) (mem:q∈S) :
        u^k*(X/q) ≤ C*(tray Y P k (S.erase q) (X/q)).card:=by
      obtain ⟨pq,sm,_⟩:=z.1 q mem
      apply ih (z.drop mem) _ ((Nat.div_le_self _ _).trans le)
      apply (Nat.le_div_iff_mul_le pq.pos).mpr
      rw [pow_succ Y,←mul_assoc] at size
      exact (Nat.mul_le_mul_left _ sm).trans size
    have d:=sum_le_sum layer
    rw [←mul_sum,←mul_sum] at d
    have f:=multiplicity (fun q h=>⟨(z.1 q h).1,(z.1 q h).2.1⟩) yp X k
    calc
      _ = u^k*(u*X):=by rw [pow_succ,mul_assoc]
      _ ≤ u^k*(16*mass S X):=Nat.mul_le_mul_left _ (z.supply ph room)
      _ = 16*(u^k*∑q∈S,X/q):=by unfold mass;ring
      _ ≤ 16*(C*((k+1)*(tray Y P (k+1) S X).card)) :=
        Nat.mul_le_mul_left 16 (d.trans (Nat.mul_le_mul_left C f))
      _ = _:=by unfold C;rw [pow_succ,Nat.factorial_succ];ring

#print axioms supply_count

end Torus.Distribution.Surge
