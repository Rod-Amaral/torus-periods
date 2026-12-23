import TorusFiveArborOrbitRayTrioAssembly
namespace Torus.Duplex.Trio
open Digits Ovals Mix Finset
open scoped Classical
variable {a b d c r m n t p q:ℕ} [Fact q.Prime]

open Torus.High Ridge Ridge.Palette
variable {K N M y x h g:ℕ}


theorem enough (S:Triad.Scheme q) (V:3≤S.hot.card) (F:SeamData q p a b)
    (H:(q-1)*c≤q^b-(p+1))
    (I:q*(p+1)≤2^(a+1)+((q-1)*(q^b-(p+1))+2*(S.hot.card-3)*c)):
    exactFormula (2*q*p)=Palette.ceiling q p a b:=by
  have P:=F.top
  have R:=F.high
  have T:=F.base
  have G:=F.gap.1
  have W:=F.prime.one_lt
  have Y:0<a:=by by_contra! h;rw [show a=0 by omega,pow_zero] at T;omega
  have B:=Nat.mul_le_mul_right c (show 17≤q from F.big)
  rw [Nat.sub_mul,one_mul] at H
  apply F.selection.mpr
  have J:=volume (q:=q) (C₀:=S) (a:=a-1) (b:=b-1) (t:=p+1) (c:=c)
    (g:=q^b-(p+1)) V
  rw [Nat.sub_add_cancel G,show a-1+2=a+1 by omega] at J
  have D:2^(a-1)*2=2^a:=by rw [←pow_succ,Nat.sub_add_cancel Y]
  have T₂:=F.size
  rw [pow_succ 2 a] at T₂
  have T₃:=Nat.mul_le_mul_right (p+1) F.big
  exact J (by omega) (by rw [Nat.sub_mul,one_mul];omega) (by omega) I
    (by rw [mul_left_comm q 2];omega)


theorem enough_six (S:Triad.Scheme q) (V:S.hot.card=6) (F:SeamData q p a b)
    (I:q*(p+1)≤2^(a+1)+((q-1)*(q^b-(p+1))+6*((q^b-(p+1))/(q-1)))):
    exactFormula (2*q*p)=p^2*(2^(a+1)*q^(b+2)):=by
  apply enough S (by omega) F (Nat.mul_div_le _ _)
  rw [V]
  exact I

theorem least (S:Triad.Scheme q) (V:S.hot.card=6) (F:SeamData q p a b)
    (I:q*(p+1)≤2^(a+1)+((q-1)*(q^b-(p+1))+6*((q^b-(p+1))/(q-1)))):
    IsLeast {r|SetPeriod (2*q*p) r} (p^2*(2^(a+1)*q^(b+2))) ∧
    ∀r,SetPeriod (2*q*p) r → p^2*(2^(a+1)*q^(b+2))∣r:=by
  have H:=all_widths _ F.width
  rwa [enough_six S V F I] at H

end Torus.Duplex.Trio
