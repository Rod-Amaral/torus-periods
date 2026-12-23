import TorusFiveArborOrbitRayPrism
namespace Torus.Duplex.Reflection
open Digits Ovals Mix Finset
open scoped Classical
noncomputable section
variable {q:ℕ} [Fact q.Prime]
local notation "K" => ZMod q
variable {a b d e f g h r s t u v w x y z:ZMod q}


theorem minus_three (O:q%3=2) (B:3<q):¬IsSquare (-3:ZMod q):=by
  rintro ⟨x,H⟩
  have E:=(twice_nonzero (by omega:2<q))
  let r:K:=(x-1)/2
  have G:r^2+r+1=0:=by
    unfold r
    field_simp
    linear_combination -H
  have R:r^3=1:=by linear_combination (r-1)*G
  have J:r^q=r^2:=by
    conv_lhs=>arg 2;rw [show q=3*(q/3)+2 by omega]
    rw [pow_add,pow_mul,R,one_pow,one_mul]
  have L:r=1:=by
    rw [ZMod.pow_card] at J
    have V:r≠0:=by intro h;rw [h] at R;simp at R
    apply mul_left_cancel₀ V
    rw [←sq,mul_one,J.symm]
  have U:(3:K)=0:=by rw [L] at G;linear_combination G
  exact Nat.not_dvd_of_pos_of_lt (by decide:0<3) B
    ((ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using U))

structure Good (q:ℕ) [Fact q.Prime]:Prop where
  big:17≤q
  one:¬IsSquare (-1:ZMod q)
  two:¬IsSquare (-2:ZMod q)
  three:¬IsSquare (-3:ZMod q)

theorem good (H:q%24=23):Good q:=by
  have N:=(twice_nonzero (by omega:2<q))
  have A:=power_minus (by omega:q%4=3)
  have B:=power_two (by omega:q%8=7)
  refine ⟨by omega,not_square (by omega) (by simp) A,
    not_square (by omega) (neg_ne_zero.mpr N) ?_,minus_three (by omega) (by omega)⟩
  rw [show (-2:K)= -1*2 by ring,mul_pow,A,B,mul_one]

end
end Torus.Duplex.Reflection
