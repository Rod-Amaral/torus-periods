import TorusFiveArborOrbitRayPackAssembly
namespace Torus.Duplex.Pack
open Digits Ovals Mix Finset
open scoped Classical
variable {a b d c r m n t p q:ℕ} [Fact q.Prime]

open Torus.High Ridge Ridge.Palette
variable {K N M y x h g:ℕ}



omit [Fact q.Prime] in
theorem reserve (F:SeamData q p a b) (A:2^d≤q)
    (H:(q-1)*c≤q^b-(p+1)):d≤a+1 ∧ 4*(q*(2*c))≤2^(a+1-d):=by
  have P:=F.top
  have R:=F.high
  have Z:=F.size
  have B:=F.big
  have T:=Nat.mul_le_mul_right (p+1) B
  have Q:q≤2^(a+1):=by have :=Nat.le_mul_of_pos_right q (Nat.succ_pos p);omega
  have D:d≤a+1:=by
    by_contra! L
    exact (Nat.pow_lt_pow_right (by decide:1<2) L).not_ge (A.trans Q)
  refine ⟨D,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0<2^d by positivity)
  rw [←pow_add,Nat.sub_add_cancel D]
  have V:=Nat.mul_le_mul_right c B
  rw [Nat.sub_mul,one_mul] at H
  have G:17*(8*(q*c))≤16*(p+1):=by omega
  have J:=Nat.mul_le_mul_left q G
  rw [mul_left_comm q 17,mul_left_comm q 16] at J
  have L:=Nat.mul_le_mul_left (4*(q*(2*c))) A
  apply L.trans
  rw [mul_left_comm q 2,show 4*(2*(q*c))=8*(q*c) by omega,mul_comm (8*(q*c)) q]
  omega

theorem enough (S:Fill.Scheme q) (V:2^S.size≤S.hot.card+1) (A:2^S.size≤q)
    (F:SeamData q p a b) (H:(q-1)*c≤q^b-(p+1))
    (I:q*(p+1)≤2^(a+1)+((q-1)*(q^b-(p+1))+2*(S.hot.card+1-2^S.size)*c)):
    exactFormula (2*q*p)=Palette.ceiling q p a b:=by
  obtain ⟨D,L⟩:=reserve F A H
  have P:=F.top
  have R:=F.high
  have G:=F.gap.1
  have B:=Nat.mul_le_mul_right c (show 17≤q from F.big)
  have U:=H
  rw [Nat.sub_mul,one_mul] at U
  apply F.selection.mpr
  let _ : Fill.Scheme q:=S
  have J:=volume (q:=q) (C₀:=S) (a:=a+1-S.size) (b:=b-1) (t:=p+1) (c:=c)
    (g:=q^b-(p+1)) V
  rw [Nat.sub_add_cancel G,show a+1-S.size+Fill.width q=a+1 from Nat.sub_add_cancel D] at J
  exact J (by omega) H (by omega) I L

theorem small (S:Fill.Scheme q) (V:S.hot.card+1=2^S.size+h) (A:2^S.size≤q)
    (F:SeamData q p a b)
    (I:q*(p+1)≤2^(a+1)+((q-1)*(q^b-(p+1))+2*h*((q^b-(p+1))/(q-1)))):
    exactFormula (2*q*p)=p^2*(2^(a+1)*q^(b+2)):=by
  apply enough S (by omega) A F (Nat.mul_div_le _ _)
  rw [V,Nat.add_sub_cancel_left]
  exact I

theorem least (S:Fill.Scheme q) (V:S.hot.card+1=2^S.size+h) (A:2^S.size≤q)
    (F:SeamData q p a b)
    (I:q*(p+1)≤2^(a+1)+((q-1)*(q^b-(p+1))+2*h*((q^b-(p+1))/(q-1)))):
    IsLeast {r|SetPeriod (2*q*p) r} (p^2*(2^(a+1)*q^(b+2))) ∧
    ∀r,SetPeriod (2*q*p) r → p^2*(2^(a+1)*q^(b+2))∣r:=by
  have H:=all_widths _ F.width
  rwa [small S V A F I] at H

end Torus.Duplex.Pack
