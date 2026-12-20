import TorusFiveDigitEnd
import TorusFiveSixFinal

/-! A sharp threshold for a binary row factor and an odd prime. -/
namespace Torus.BinaryCases
variable {p : ℕ}

theorem upper32 (hp : p.Prime) (big : 17 ≤ p) (small : p ≤ 31) :
    SetPeriod (2*p) (32*p^2) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have lt : 2 < p := by omega
  have hc := (Nat.coprime_primes hp Nat.prime_two).mpr lt.ne'
  have pe := plane p hp lt
  have full : tau (2^1) (2^1) = 2*2^1 := Six.base2
  have eq := Transfer.product p p 1 1 4 Nat.one_pos hp.pos hp.pos
    (hc.mul_left hc) (by rw [pe];omega) full
  have e : tau (2*p) (32*p) = 2*(p+1) := by
    rw [pe,pow_one,Nat.mul_comm p 2,Nat.mul_comm p (2^(1+4))] at eq
    exact eq
  apply binary (k:=5) hp (by omega) (by decide)
  rw [← e]
  exact tau_spec (by omega) (by change 0 < 32*p;omega)

theorem width32 [NeZero p] (hp : p.Prime) (big : 17 ≤ p) (small : p ≤ 31)
    (pr : Rigid.Complete p false) (hr : Rigid.Complete p true) :
    exactFormula (2*p) = 32*p^2 := by
  apply level (k:=4) hp (by omega) (upper32 hp big small)
  rintro ⟨f,h⟩
  let D : Board p 4 := ⟨hp,by omega,f,h⟩
  have := D.threshold pr hr big
  omega

#print axioms width32
end Torus.BinaryCases
