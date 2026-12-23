import TorusFiveArborOrbitRaySeamTest
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}

variable {u v w s x y z:ℕ}

open Torus.High
variable {D A K B N:ℕ}


theorem SeamData.can (F:SeamData q p a b)
    (H:q*(p+1)≤2^(a+1)+(q-1)*(q^b-(p+1))):
    exactFormula (2*q*p)=ceiling q p a b:=by
  have E:2*(p+1)-q^b+(q^b-(p+1))=p+1:=by have :=F.top;have :=F.high;omega
  have U:=Nat.mul_le_mul_right (p+1) F.big
  have Y:=(congrArg (fun x:ℕ=>(q-1)*x) E)
  rw [mul_add,Nat.sub_mul q 1 (p+1),one_mul] at Y
  have Z:BlendData q p a b:=⟨F.prime,F.qprime,F.big,F.large,F.gap.2.2,F.base,
    ⟨_,F.size,F.gap.2.1,by omega⟩,by omega,F.short⟩
  exact Z.critical.1

def transition (q p a b:ℕ):=
    if q*(p+1)≤2^(a+1)+(q-1)*(q^b-(p+1))
    then p^2*(2^(a+1)*q^(b+2)) else p^2*(2^(a+2)*q^(b+2))

theorem SeamData.arithmetic (F:SeamData q p a b)
    (H:q*(p+1)≤2^(a+1)+(q-1)*(q^b-(p+1)) ∨
       2^(a+1)+(q-1)*(q^b-(p+1)+4*scraps q b (p+1))<q*(p+1)):
    exactFormula (2*q*p)=transition q p a b:=by
  unfold transition
  split_ifs with h
  · exact F.can h
  rw [F.cannot (H.resolve_left h),ceiling];ring

theorem SeamData.sharp (F:SeamData q p a b)
    (H:q^b-(p+1)<q-2 ∨ q*q^b≤2^(a+1)+(2*q-1)*(q-2)):
    exactFormula (2*q*p)=transition q p a b:=by
  apply F.arithmetic
  by_cases G:q^b-(p+1)<q-2
  · rw [scraps,Nat.div_eq_of_lt G,mul_zero,add_zero]
    omega
  left
  have C:=H.resolve_left G
  have L:=Nat.mul_le_mul_left (2*q-1) (le_of_not_gt G)
  have D:2*q-1=q+(q-1):=by have :=F.big;omega
  have Z:(2*q-1)*(q^b-(p+1))=(q*q^b-q*(p+1))+(q-1)*(q^b-(p+1)):=by
    rw [D,add_mul,Nat.mul_sub q]
  rw [Z] at L
  have :=Nat.mul_le_mul_left q F.top
  omega

theorem SeamData.least (F:SeamData q p a b)
    (H:q^b-(p+1)<q-2 ∨ q*q^b≤2^(a+1)+(2*q-1)*(q-2)):
    IsLeast {r|SetPeriod (2*q*p) r} (transition q p a b) ∧
    ∀r,SetPeriod (2*q*p) r → transition q p a b∣r:=by
  rw [←F.sharp H]
  exact all_widths _ F.width

end Torus.Duplex.Ridge.Palette
