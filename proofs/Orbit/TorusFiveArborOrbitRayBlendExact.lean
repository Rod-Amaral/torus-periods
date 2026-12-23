import TorusFiveArborOrbitRayBlendEdges
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}


theorem BlendData.critical (E:BlendData q p a b):
    exactFormula (2*q*p)=ceiling q p a b ∧
    IsLeast {r|Cutoff.Period (2*q*p) (2*q*(p+1)) r} (ceiling q p a b) ∧
      ∀r,Cutoff.Period (2*q*p) (2*q*(p+1)) r ↔ 0<r ∧ ceiling q p a b∣r:=by
  have P:=E.prime
  have Q:=E.qprime
  have :=E.big
  have :=E.large
  have S:Squarefree (2*q*p):=(three_primes Q E.big P (by omega)).1
  have C:ceiling q p a b=saddle q p a b*(2*q*p):=by unfold ceiling saddle;ring
  have K:=E.upper
  rw [C] at K ⊢
  apply Cutoff.single_corner E.size E.positive S K E.below
  · rw [Nat.primeFactors_mul (by omega) P.ne_zero,factors Q,P.primeFactors]
    intro r hr
    simp only [mem_union,mem_insert,mem_singleton] at hr
    rcases hr with (e|e)|e<;>subst r
    · exact E.left.ge
    · exact E.right.ge
    rw [E.top,show 2*(2*q*p)=2*q*(2*p) by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  intro r hr
  obtain ⟨R,V,_⟩:=Nat.mem_primeFactors.mp hr
  refine Nat.mem_primeFactors.mpr ⟨R,?_,(show 0<2*q*p by have :=P.pos;positivity).ne'⟩
  rcases R.dvd_mul.mp V with G|G
  · rcases R.dvd_mul.mp G with X|Y
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (R.dvd_of_dvd_pow X) _) _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (R.dvd_of_dvd_pow Y) _) _
  exact dvd_mul_of_dvd_right G _

theorem BlendData.least (E:BlendData q p a b):
    IsLeast {r|SetPeriod (2*q*p) r} (p^2*(2^(a+1)*q^(b+2))) ∧
    ∀r,SetPeriod (2*q*p) r → p^2*(2^(a+1)*q^(b+2))∣r:=by
  have H:=all_widths _ E.size
  rwa [E.critical.1] at H


end Torus.Duplex.Ridge.Palette
