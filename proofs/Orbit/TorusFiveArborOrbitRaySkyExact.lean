import TorusFiveArborOrbitRaySkyReady
namespace Torus.Duplex.Sky
open Fill Finset Dusk
open scoped Classical
noncomputable section
variable {q k d n h:ℕ} [Fact q.Prime]
local notation "F" => ZMod q
variable {u v w:ZMod q}

open Digits Ovals Mix Torus.High Ridge Ridge.Palette
variable {T:Tile q k d} {a b p:ℕ}

theorem Ready.least (L:Ready T h) (M:h+1=2^(d+1)+k+n) (F₀:SeamData q p a b)
    (I:q*(p+1)≤2^(a+1)+((q-1)*(q^b-(p+1))+2*n*((q^b-(p+1))/(q-1)))):
    IsLeast {r|SetPeriod (2*q*p) r} (p^2*(2^(a+1)*q^(b+2))) ∧
    ∀r,SetPeriod (2*q*p) r → p^2*(2^(a+1)*q^(b+2))∣r:=by
  obtain ⟨S,V,W⟩:=L.scheme M
  exact Pack.least S V W F₀ I

theorem Ready.many (L:Ready T h) (M:h+1=2^(d+1)+k+(n+1)) (Q:17≤q) (N:ℕ):
    ∃a b:ℕ,∃S:Finset ℕ,S.card=N ∧
      ∀p∈S,N<p ∧ SeamData q p a b ∧
        2^(a+1)+(q-1)*(q^b-(p+1))+2*n*((q^b-(p+1))/(q-1))+N<q*(p+1) ∧
        q*(p+1)≤2^(a+1)+((q-1)*(q^b-(p+1))+(2*n+2)*((q^b-(p+1))/(q-1))) ∧
        exactFormula (2*q*p)=p^2*(2^(a+1)*q^(b+2)):=by
  obtain ⟨S,V,W⟩:=L.scheme M
  exact Pack.many S V W Q N

end
end Torus.Duplex.Sky
