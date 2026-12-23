import TorusFiveArborOrbitRayShedMinimal
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
namespace Torus.Duplex.Reflection
open Digits Ovals Mix Finset
open scoped Classical
noncomputable section
variable {q:ℕ} [Fact q.Prime]
local notation "K" => ZMod q
variable {a b d e f g h r s t u v w x y z:ZMod q}


theorem power_minus (O:q%4=3):(-1:K)^(q/2)=-1:=by
  rw [show q/2=2*(q/4)+1 by omega,pow_succ,pow_mul,neg_one_sq,one_pow,one_mul]

theorem not_square (O:2<q) (X:x≠0) (Y:x^(q/2)=-1):¬IsSquare x:=by
  have H:=FiniteField.isSquare_iff
    (show ringChar K≠2 by rw [ZMod.ringChar_zmod_n];omega) X
  rw [ZMod.card] at H
  exact fun E=>Loom.sign_ne O ((H.mp E).symm.trans Y)

theorem twice_nonzero (O:2<q):(2:K)≠0:=by
  intro E
  exact Nat.not_dvd_of_pos_of_lt (by decide:0<2) O
    ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using E))

theorem power_two (O:q%8=7):(2:K)^(q/2)=1:=by
  let L:=AlgebraicClosure K
  let e:=algebraMap K L
  obtain ⟨i,H⟩:=IsAlgClosed.exists_pow_nat_eq (-1:L) (by decide:0<2)
  have I:i^4=1:=by rw [show (4:ℕ)=2*2 by decide,pow_mul,H,neg_one_sq]
  have J:i^q= -i:=by
    conv_lhs=>arg 2;rw [show q=4*(q/4)+2+1 by omega]
    rw [pow_succ,pow_add,pow_mul,I,one_pow,one_mul,H,neg_one_mul]
  have A:((1:L)+i)^8=2^4:=by linear_combination (i^6+8*i^5+27*i^4+48*i^3+43*i^2+8*i-15)*H
  have B:((1:L)+i)^(q+1)=2:=by
    rw [pow_succ,add_pow_char,one_pow,J]
    linear_combination -H
  rw [show q+1=8*(q/8+1) by omega,pow_mul,A,←pow_mul,
    show 4*(q/8+1)=q/2+1 by omega,pow_succ] at B
  have N:(2:L)≠0:=by
    have :=((map_ne_zero e).mpr (twice_nonzero (by omega:2<q)))
    simpa only [map_ofNat] using this
  apply e.injective
  simp only [map_pow,map_ofNat,map_one]
  exact mul_right_cancel₀ N (by rwa [one_mul])

end
end Torus.Duplex.Reflection
