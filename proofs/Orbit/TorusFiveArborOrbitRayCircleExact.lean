import TorusFiveArborOrbitRayCircleScheme
namespace Torus.Duplex.Circle
open Digits Ovals Mix Finset
open scoped Classical
variable {a b d c r m n t p q:ℕ} [Fact q.Prime]

open Torus.High Ridge Ridge.Palette
variable {K N M y x h g:ℕ}

variable {e z u v k f:ℕ}


omit [Fact q.Prime] in
theorem succeeds (R:∀e:ℕ,q+1≠2^e) (F:SeamData q p a b)
    (I:q*(p+1)≤2^(a+1)+((q-1)*(q^b-(p+1))+4*((q^b-(p+1))/(q-1)))):
    exactFormula (2*q*p)=p^2*(2^(a+1)*q^(b+2)):=by
  let _ : Fact q.Prime:=⟨F.qprime⟩
  obtain ⟨S,E⟩:=three (q:=q) (by have :=F.big;omega) R
  apply Doubled.enough S (by omega) F (Nat.mul_div_le _ _)
  rw [E]
  exact I

omit [Fact q.Prime] in
theorem least (R:∀e:ℕ,q+1≠2^e) (F:SeamData q p a b)
    (I:q*(p+1)≤2^(a+1)+((q-1)*(q^b-(p+1))+4*((q^b-(p+1))/(q-1)))):
    IsLeast {r|SetPeriod (2*q*p) r} (p^2*(2^(a+1)*q^(b+2))) ∧
    ∀r,SetPeriod (2*q*p) r → p^2*(2^(a+1)*q^(b+2))∣r:=by
  have H:=all_widths _ F.width
  rwa [succeeds R F I] at H

omit [Fact q.Prime] in
theorem many_three (Q:q.Prime) (O:17≤q) (R:∀e:ℕ,q+1≠2^e) (N:ℕ):
    ∃a b:ℕ,∃S:Finset ℕ,S.card=N ∧
      ∀p∈S,N<p ∧ SeamData q p a b ∧
        2^(a+1)+(q-1)*(q^b-(p+1))+2*((q^b-(p+1))/(q-1))+N<q*(p+1) ∧
        q*(p+1)≤2^(a+1)+((q-1)*(q^b-(p+1))+4*((q^b-(p+1))/(q-1))) ∧
        exactFormula (2*q*p)=p^2*(2^(a+1)*q^(b+2)):=by
  let _ : Fact q.Prime:=⟨Q⟩
  obtain ⟨S,E⟩:=three (q:=q) (by omega) R
  exact Reflection.many (k:=1) S E O N

end Torus.Duplex.Circle
