import TorusFiveArborOrbitRayPackSeven
namespace Torus.Duplex.Gold
open Digits Ovals Mix Finset
open scoped Classical
variable {a b d c r m n t p q:ℕ} [Fact q.Prime]

open Torus.High Ridge Ridge.Palette
variable {K N M y x h g:ℕ}

variable {e z u v k f:ℕ}


omit [Fact q.Prime] in
theorem eight (R:q%60=59) (F:SeamData q p a b)
    (I:q*(p+1)≤2^(a+1)+((q-1)*(q^b-(p+1))+8*((q^b-(p+1))/(q-1)))):
    exactFormula (2*q*p)=p^2*(2^(a+1)*q^(b+2)):=by
  let _ : Fact q.Prime:=⟨F.qprime⟩
  obtain ⟨S,E,V⟩:=seven (q:=q) R
  exact Pack.small (h:=4) S (by rw [E,V];decide) (by rw [V];norm_num;omega) F I

omit [Fact q.Prime] in
theorem least_eight (R:q%60=59) (F:SeamData q p a b)
    (I:q*(p+1)≤2^(a+1)+((q-1)*(q^b-(p+1))+8*((q^b-(p+1))/(q-1)))):
    IsLeast {r|SetPeriod (2*q*p) r} (p^2*(2^(a+1)*q^(b+2))) ∧
    ∀r,SetPeriod (2*q*p) r → p^2*(2^(a+1)*q^(b+2))∣r:=by
  have H:=all_widths _ F.width
  rwa [eight R F I] at H

omit [Fact q.Prime] in
theorem many_eight (Q:q.Prime) (R:q%60=59) (N:ℕ):
    ∃a b:ℕ,∃S:Finset ℕ,S.card=N ∧
      ∀p∈S,N<p ∧ SeamData q p a b ∧
        2^(a+1)+(q-1)*(q^b-(p+1))+6*((q^b-(p+1))/(q-1))+N<q*(p+1) ∧
        q*(p+1)≤2^(a+1)+((q-1)*(q^b-(p+1))+8*((q^b-(p+1))/(q-1))) ∧
        exactFormula (2*q*p)=p^2*(2^(a+1)*q^(b+2)):=by
  let _ : Fact q.Prime:=⟨Q⟩
  obtain ⟨S,E,V⟩:=seven (q:=q) R
  exact Pack.many (k:=3) S (by rw [E,V];decide) (by rw [V];norm_num;omega) (by omega) N

end Torus.Duplex.Gold
