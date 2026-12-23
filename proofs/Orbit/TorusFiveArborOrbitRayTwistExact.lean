import TorusFiveArborOrbitRayTwistAssembly
namespace Torus.Duplex.Twist
open Digits Ovals Mix Finset
open scoped Classical
variable {a b d c r m n t p:ℕ}

open Torus.High Ridge Ridge.Palette
variable {K N M y x:ℕ}


theorem enough (F:SeamData 17 p a b)
    (I:17*(p+1)≤2^(a+1)+257*((17^b-(p+1))/16)):
    exactFormula (2*17*p)=Palette.ceiling 17 p a b:=by
  have P:=F.top
  have R:=F.high
  have T:=F.base
  have G:=F.gap.1
  have W:=F.prime.one_lt
  have Y:0<a:=by by_contra! h;rw [show a=0 by omega,pow_zero] at T;omega
  apply F.selection.mpr
  have H:=volume (a:=a-1) (b:=b-1) (t:=p+1) (c:=(17^b-(p+1))/16)
  rw [Nat.sub_add_cancel G,show a-1+2=a+1 by omega,Nat.sub_add_cancel Y] at H
  exact H (by omega) I (by omega) (by omega)

theorem succeeds (F:SeamData 17 p a b)
    (I:17*(p+1)≤2^(a+1)+257*((17^b-(p+1))/16)):
    IsLeast {r|SetPeriod (2*17*p) r} (p^2*(2^(a+1)*17^(b+2))) ∧
    ∀r,SetPeriod (2*17*p) r → p^2*(2^(a+1)*17^(b+2))∣r:=by
  have H:=all_widths _ F.width
  rwa [enough F I] at H

theorem beyond (F:SeamData 17 p a b)
    (I:17*(p+1)≤2^(a+1)+257*((17^b-(p+1))/16))
    (J:2^(a+1)+16*(17^b-(p+1))<17*(p+1)):
    cutoff 17 a b<p+1 ∧ exactFormula (2*17*p)≠Palette.transition 17 p a b ∧
      2*exactFormula (2*17*p)=Palette.transition 17 p a b:=by
  have P:=F.prime.pos
  have A:¬17*(p+1)≤2^(a+1)+(17-1)*(17^b-(p+1)):=J.not_ge
  refine ⟨lt_of_not_ge (mt F.low_iff.mp A),?_⟩
  rw [Palette.transition,ite_eq_right A,enough F I,Palette.ceiling]
  have G:0<p^2*(2^(a+1)*17^(b+2)):=by positivity
  have E:2*(p^2*(2^(a+1)*17^(b+2)))=p^2*(2^(a+2)*17^(b+2)):=by ring
  omega

end Torus.Duplex.Twist
