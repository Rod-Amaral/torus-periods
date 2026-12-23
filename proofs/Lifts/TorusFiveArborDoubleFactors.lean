import TorusFiveArborDoublePattern
namespace Torus.Projection.Box.Cycle.Pattern
open Finset Torus.Shear Rigid Torus.Compression.Pivot.Rows.Sample
open scoped Classical
variable {r h l t:ℕ} {u v w u₁ v₁ w₁:ℕ→Bool}
variable {ι:Type} {p q a b k m n:ℕ} {S T V W:Finset ι} {i j:ι} {f:ι→Point}

variable {M:Site→ℕ} {x y z:Item M}

open scoped Nat

theorem take_prime (H:0<m.primeFactors.card):
    ∃p a r:ℕ,p.Prime ∧ 0<a ∧ 0<r ∧ (p^a).Coprime r ∧ p^a*r=m ∧
      m.primeFactors.card=r.primeFactors.card+1:=by
  obtain ⟨p,P⟩:=card_pos.mp H
  obtain ⟨hp,D,N⟩:=Nat.mem_primeFactors.mp P
  let r:=ordCompl[p] m
  let a:=m.factorization p
  have E:p^a*r=m:=by rw [mul_comm];exact Nat.div_mul_cancel (Nat.ordProj_dvd m p)
  have C:(p^a).Coprime r:=(Nat.coprime_ordCompl hp N).pow_left a
  have A:0<a:=hp.factorization_pos_of_dvd N D
  refine ⟨p,a,r,hp,A,Nat.pos_of_mul_pos_left (show 0<p^a*r by rw [E];omega),C,E,?_⟩
  have F:=(C.primeFactors_mul)
  rw [E] at F
  rw [F,card_union_of_disjoint C.disjoint_primeFactors,Nat.primeFactors_prime_pow A.ne' hp,
    card_singleton,add_comm]

theorem many (H:2<m.primeFactors.card):∃M:Site→ℕ,Factors M ∧ size M=m:=by
  obtain ⟨p,a,r,hp,A,_,C,E,F⟩:=take_prime (m:=m) (by omega)
  obtain ⟨q,b,s,hq,B,_,D,G,J⟩:=take_prime (m:=r) (by omega)
  have Z:1<s:=Nat.nonempty_primeFactors.mp (card_pos.mp (by omega))
  rw [←G] at C E
  let M:Site→ℕ:=![p^a,q^b,s]
  refine ⟨M,⟨?_,?_,?_⟩,?_⟩
  · intro d
    fin_cases d
    · exact Nat.one_lt_pow A.ne' hp.one_lt
    · exact Nat.one_lt_pow B.ne' hq.one_lt
    exact Z
  · exact (Nat.coprime_mul_iff_right.mp C).1
  · exact (Nat.coprime_mul_iff_right.mp C).2.mul_left D
  change p^a*q^b*s=m
  rw [mul_assoc,E]

theorem few (N:0<m) (H:m.primeFactors.card≤2):
    ∃p q a b:ℕ,p.Prime ∧ q.Prime ∧ (p^a).Coprime (q^b) ∧ p^a*q^b=m:=by
  by_cases Z:m.primeFactors.card=0
  · have R:=(Nat.primeFactors_eq_empty.mp (card_eq_zero.mp Z)).resolve_left N.ne'
    exact ⟨2,2,0,0,Nat.prime_two,Nat.prime_two,by decide,by simp [R]⟩
  obtain ⟨p,a,r,hp,_,R,C,E,F⟩:=take_prime (m:=m) (by omega)
  by_cases U:r.primeFactors.card=0
  · have V:=(Nat.primeFactors_eq_empty.mp (card_eq_zero.mp U)).resolve_left R.ne'
    exact ⟨p,2,a,0,hp,Nat.prime_two,by rw [pow_zero,←V];exact C,
      by rw [pow_zero,←V,E]⟩
  obtain ⟨q,b,s,hq,_,S,_,G,J⟩:=take_prime (m:=r) (by omega)
  have W:=(Nat.primeFactors_eq_empty.mp (card_eq_zero.mp (show s.primeFactors.card=0 by omega))).resolve_left S.ne'
  rw [W,mul_one] at G
  exact ⟨p,q,a,b,hp,hq,by rw [G];exact C,by rw [G,E]⟩

#print axioms many
#print axioms few

end Torus.Projection.Box.Cycle.Pattern
