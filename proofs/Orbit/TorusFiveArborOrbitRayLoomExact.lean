import TorusFiveArborOrbitRayLoomAssembly
namespace Torus.Duplex.Loom
open Digits Ovals Mix Finset
open scoped Classical
variable {a b d c r m n t p q:ℕ} [Fact q.Prime]

open Torus.High Ridge Ridge.Palette
variable {K N M y x h g:ℕ}


omit [Fact q.Prime] in
theorem price (O:2<q) (V:1≤h) (U:h≤q):
    ((q-1)^2+(h-1))+(q+(q-h))=q*q:=by
  have E:1+(q-1)=q:=by omega
  have G:(q-1)^2+2*q=q*q+1:=by nlinarith
  omega

theorem Scheme.enough (S:Scheme q) (V:1≤S.hot.card) (F:SeamData q p a b)
    (H:(q-1)*c≤q^b-(p+1)) (I:q*(p+1)≤2^(a+1)+((q-1)^2+(S.hot.card-1))*c):
    exactFormula (2*q*p)=Palette.ceiling q p a b:=by
  have P:=F.top
  have R:=F.high
  have T:=F.base
  have G:=F.gap.1
  have W:=F.prime.one_lt
  have Y:0<a:=by by_contra! h;rw [show a=0 by omega,pow_zero] at T;omega
  have U:S.hot.card≤q:=by simpa only [ZMod.card] using card_le_univ S.hot
  have D:=congrArg (fun t:ℕ=>t*c) (price S.odd V U)
  rw [add_mul,mul_assoc q] at D
  have B:=Nat.mul_le_mul_right c (show q≤2*(q-1) by have :=F.big;omega)
  rw [mul_assoc] at B
  apply F.selection.mpr
  have J:=volume (q:=q) (C₀:=S) (a:=a-1) (b:=b-1) (t:=p+1) (c:=c)
  rw [Nat.sub_add_cancel G,show a-1+2=a+1 by omega,Nat.sub_add_cancel Y] at J
  exact J (by omega) (by omega) (by omega) (by omega)

theorem succeeds (F:SeamData q p a b)
    (I:q*(p+1)≤2^(a+1)+((q-1)^2+1)*((q^b-(p+1))/(q-1))):
    exactFormula (2*q*p)=p^2*(2^(a+1)*q^(b+2)):=by
  obtain ⟨S,E⟩:=two_points (q:=q) (by have :=F.big;omega)
  apply Scheme.enough S (by omega) F (Nat.mul_div_le _ _)
  rw [E]
  exact I

theorem least (F:SeamData q p a b)
    (I:q*(p+1)≤2^(a+1)+((q-1)^2+1)*((q^b-(p+1))/(q-1))):
    IsLeast {r|SetPeriod (2*q*p) r} (p^2*(2^(a+1)*q^(b+2))) ∧
    ∀r,SetPeriod (2*q*p) r → p^2*(2^(a+1)*q^(b+2))∣r:=by
  have H:=all_widths _ F.width
  rwa [succeeds F I] at H

end Torus.Duplex.Loom
