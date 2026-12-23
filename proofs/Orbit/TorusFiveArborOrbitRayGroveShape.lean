import TorusFiveArborOrbitRayGroveProduct
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}


theorem Ordered.append (R:2≤r) (O:Ordered r) (Q:q.Prime) (Z:r<q):Ordered (r*q):=by
  have E:(r*q).primeFactors=insert q r.primeFactors:=by
    rw [Nat.primeFactors_mul (by omega) Q.ne_zero,Q.primeFactors,union_comm,singleton_union]
  have B (l:ℕ) (D:l∈r.primeFactors):l<q:=
    (Nat.le_of_dvd (show 0<r by omega) (Nat.mem_primeFactors.mp D).2.1).trans_lt Z
  have M (l:ℕ) (L:l≤q):prior (r*q) l=prior r l:=by
    unfold prior width
    rw [E,filter_insert,ite_eq_right L.not_gt]
    refine prod_congr rfl ?_
    intro x X
    have H:=(mem_filter.mp X).1
    have P:=(Nat.mem_primeFactors.mp H).1
    have K:¬x∣q:=fun D=>(B _ H).ne ((Nat.prime_dvd_prime_iff_eq P Q).mp D)
    rw [Nat.factorization_mul (by omega) Q.ne_zero,add_apply,
      Nat.factorization_eq_zero_of_not_dvd K,add_zero]
  intro l L
  rw [E] at L
  rcases mem_insert.mp L with V|V
  · subst l
    rw [M _ le_rfl,prior,filter_eq_self.mpr B]
    exact (Nat.prod_primeFactors_pow_factorization (by omega:r≠0)).symm.trans_lt Z
  rw [M _ (B _ V).le]
  exact O _ V

theorem append_prime (R:2≤r) (S:Squarefree r) (Q:q.Prime) (Z:r<q):
    Squarefree (r*q) ∧ (r*q).primeFactors.card=r.primeFactors.card+1:=by
  have C:=(Nat.coprime_of_lt_prime (by omega) Z Q).symm
  have B:q∉r.primeFactors:=fun H=>Z.not_ge
    (Nat.le_of_dvd (by omega) (Nat.mem_primeFactors.mp H).2.1)
  constructor
  · rw [Nat.squarefree_mul C]
    exact ⟨S,(Nat.squarefree_and_prime_pow_iff_prime.mpr Q).1⟩
  rw [Nat.primeFactors_mul (by omega) Q.ne_zero,Q.primeFactors,union_comm,singleton_union,
    card_insert_of_notMem B]

theorem many_bases (k:ℕ):∃r:ℕ,2≤r ∧ Ordered r ∧ Squarefree r ∧ r.primeFactors.card=k+1:=by
  induction k with
  | zero=>
    refine ⟨2,le_rfl,?_,(Nat.squarefree_and_prime_pow_iff_prime.mpr Nat.prime_two).1,?_⟩
    · intro l L
      rw [Nat.prime_two.primeFactors,mem_singleton] at L
      subst l
      rw [prior,width,Nat.prime_two.primeFactors,filter_singleton,ite_eq_right (lt_irrefl _),prod_empty]
      decide
    rw [Nat.prime_two.primeFactors,card_singleton]
  | succ k ih=>
    obtain ⟨r,R,O,S,D⟩:=ih
    obtain ⟨q,Z,Q⟩:=Nat.exists_infinite_primes (r+1)
    obtain ⟨B,K⟩:=append_prime R S Q Z
    exact ⟨r*q,R.trans (Nat.le_mul_of_pos_right _ Q.pos),O.append R Q Z,B,by omega⟩
end Torus.High
