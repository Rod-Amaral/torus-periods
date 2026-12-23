import TorusFiveArborOrbitRayPrismScheme
namespace Torus.Duplex.Reflection
open Digits Ovals Mix Finset
open scoped Classical
variable {a b d c r m n t p q:ℕ} [Fact q.Prime]

open Torus.High Ridge Ridge.Palette
variable {K N M y x h g:ℕ}

variable {e z u v k f:ℕ}


omit [Fact q.Prime] in
theorem succeeds (R:q%24=23) (F:SeamData q p a b)
    (I:q*(p+1)≤2^(a+1)+((q-1)*(q^b-(p+1))+6*((q^b-(p+1))/(q-1)))):
    exactFormula (2*q*p)=p^2*(2^(a+1)*q^(b+2)):=by
  let _ : Fact q.Prime:=⟨F.qprime⟩
  obtain ⟨S,E⟩:=quad (q:=q) R
  apply Doubled.enough S (by omega) F (Nat.mul_div_le _ _)
  rw [E]
  exact I

omit [Fact q.Prime] in
theorem least (R:q%24=23) (F:SeamData q p a b)
    (I:q*(p+1)≤2^(a+1)+((q-1)*(q^b-(p+1))+6*((q^b-(p+1))/(q-1)))):
    IsLeast {r|SetPeriod (2*q*p) r} (p^2*(2^(a+1)*q^(b+2))) ∧
    ∀r,SetPeriod (2*q*p) r → p^2*(2^(a+1)*q^(b+2))∣r:=by
  have H:=all_widths _ F.width
  rwa [succeeds R F I] at H

end Torus.Duplex.Reflection
