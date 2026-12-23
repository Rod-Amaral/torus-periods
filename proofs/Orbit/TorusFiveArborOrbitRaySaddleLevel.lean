import TorusFiveArborOrbitRaySaddleLift
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}


theorem EdgeData.critical (E:EdgeData q p a b) {h:ℕ}
    (lo:tau (2*q*p) (saddle q p a b)<h)
    (hi:h≤2*tau (q*p) (q^(b+1)*p)):
    exactFormula (2*q*p)=ceiling q p a b ∧
    IsLeast {r|Cutoff.Period (2*q*p) h r} (ceiling q p a b) ∧
      ∀r,Cutoff.Period (2*q*p) h r ↔ 0<r ∧ ceiling q p a b∣r:=by
  have P:=E.prime
  have Q:=E.qprime
  have :=E.big
  have :=E.large
  have S:Squarefree (2*q*p):=(three_primes Q E.big P (by omega)).1
  have C:ceiling q p a b=saddle q p a b*(2*q*p):=by unfold ceiling saddle;ring
  have K:=E.upper
  rw [C] at K ⊢
  apply Cutoff.single_corner E.size E.positive S K lo
  · rw [Nat.primeFactors_mul (by omega) P.ne_zero,factors Q,P.primeFactors]
    have T:=primeBound Q P (by omega) (n:=b+1)
    have Y:h≤2*q*(p+1):=by rw [mul_assoc];omega
    intro r hr
    simp only [mem_union,mem_insert,mem_singleton] at hr
    rcases hr with (e|e)|e<;>subst r
    · rwa [E.left]
    · rwa [E.right]
    rw [E.top]
    exact Y.trans (by have :=Nat.mul_le_mul_left (2*q) (show p+1≤2*p by omega)
                      rw [show 4*q*p=2*q*(2*p) by ring];exact this)
  intro r hr
  obtain ⟨R,V,_⟩:=Nat.mem_primeFactors.mp hr
  refine Nat.mem_primeFactors.mpr ⟨R,?_,(show 0<2*q*p by have :=P.pos;positivity).ne'⟩
  rcases R.dvd_mul.mp V with G|G
  · rcases R.dvd_mul.mp G with X|Y
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (R.dvd_of_dvd_pow X) _) _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (R.dvd_of_dvd_pow Y) _) _
  exact dvd_mul_of_dvd_right G _

theorem EdgeData.level (E:EdgeData q p a b):
    IsLeast {r|Cutoff.Period (2*q*p) (2*q*q^b) r} (ceiling q p a b) ∧
    ∀r,Cutoff.Period (2*q*p) (2*q*q^b) r ↔ 0<r ∧ ceiling q p a b∣r:=by
  have :=E.big
  have :=E.large
  have C:=minimum_paint E.prime E.qprime (by omega) (by omega) E.low E.hi.le
  exact (E.critical E.below (by rw [mul_assoc];omega)).2


end Torus.Duplex.Ridge.Palette
