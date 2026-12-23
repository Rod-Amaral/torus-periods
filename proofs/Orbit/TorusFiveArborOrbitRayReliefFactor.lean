import TorusFiveArborOrbitRayReliefBracket
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}

variable {u v w s x y z:ℕ}


theorem val_tri (P:p.Prime) (Q:q.Prime) (O:2<q) (H:q<p) (i j:ℕ):
    (p^2*(2^i*q^j)).factorization q=j:=by
  have K:0<p^2*2^i:=by have :=P.pos;positivity
  have X:¬q∣p^2*2^i:=by
    intro D
    rcases Q.dvd_mul.mp D with D|D
    · exact H.ne ((Nat.prime_dvd_prime_iff_eq Q P).mp (Q.dvd_of_dvd_pow D))
    exact O.ne' ((Nat.prime_dvd_prime_iff_eq Q Nat.prime_two).mp (Q.dvd_of_dvd_pow D))
  rw [←mul_assoc,Nat.factorization_mul K.ne' (Nat.pow_pos Q.pos).ne',add_apply,
    Nat.factorization_eq_zero_of_not_dvd X,Nat.factorization_pow_self Q,zero_add]

theorem Relief.distinct (F:Relief q p a b):
    ∃z:ℕ,0<z ∧ ¬q∣z ∧ upper_product q p=q*exactFormula (2*q*p)*z:=by
  have :=F.big
  have :=F.large
  have P:=F.prime
  have Q:=F.qprime
  have V:1<2*q*p:=one_lt_mul_of_lt_of_le (by omega) P.one_lt.le
  have W:=(formula_period _ V).1.1.1
  obtain ⟨y,Y⟩:=(fixed_bracket P Q (by omega) F.large).2
  have L:0<upper_product q p:=by unfold upper_product;have :=P.pos;positivity
  rw [Y] at L
  have B:=Nat.pos_of_mul_pos_left L
  have J:(upper_product q p).factorization q=b+3:=by
    rw [upper_product,val_tri P Q (by omega) (by omega),F.logarithms.2]
  rw [Y,Nat.factorization_mul W.ne' B.ne',add_apply,F.q_index] at J
  have S:q∣y:=by by_contra D;rw [Nat.factorization_eq_zero_of_not_dvd D] at J;omega
  obtain ⟨z,rfl⟩:=S
  have T:=Nat.pos_of_mul_pos_left B
  refine ⟨z,T,?_,by rw [Y];ring⟩
  intro D
  have Z:=(Q.pow_dvd_iff_le_factorization T.ne' (k:=1)).mp (by rwa [pow_one])
  rw [Nat.factorization_mul Q.ne_zero T.ne',add_apply,Q.factorization_self] at J
  omega

theorem Relief.saved (F:Relief q p a b):
    q*exactFormula (2*q*p)∣upper_product q p ∧
    (upper_product q p).factorization q=(exactFormula (2*q*p)).factorization q+1:=by
  have :=F.big
  have :=F.large
  obtain ⟨z,_,_,V⟩:=F.distinct
  refine ⟨⟨z,V⟩,?_⟩
  rw [upper_product,val_tri F.prime F.qprime (by omega) (by omega),F.logarithms.2,F.q_index]

end Torus.Duplex.Ridge.Palette
