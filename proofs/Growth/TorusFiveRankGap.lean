import TorusFiveRankRatio
import TorusFiveStackUnified
namespace Torus.Distribution.Rank
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a u x b h s H X P Z U V E L B A R W G:ℕ} {S T:Finset ℕ}

theorem apart.sub (h:apart s S) (v:T⊆S) : apart s T:=
  ⟨fun _ a=>h.1 _ (v a),fun _ a _ b=>h.2 _ (v a) _ (v b)⟩

theorem apart.pos (h:apart s S) : 0<∏p∈S,p:=prod_pos (fun _ z=>(h.1 _ z).1.pos)

theorem apart.primes (h:apart s S) : (∏p∈S,p).primeFactors=S:=by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S out ih =>
    have pp:=(h.1 p (mem_insert_self _ _)).1
    have old:=h.sub (subset_insert p S)
    rw [prod_insert out,Nat.primeFactors_mul pp.ne_zero old.pos.ne',pp.primeFactors,
      singleton_union,ih old]

theorem apart.single (h:apart s S) (z:p∈S) : (∏q∈S,q).factorization p=1:=by
  rw [Nat.factorization_prod_apply (fun q v=>(h.1 q v).1.ne_zero),sum_eq_single_of_mem p z,
    (h.1 p z).1.factorization_self]
  intro q v ne
  exact Nat.factorization_eq_zero_of_not_dvd (fun dv=>ne ((Nat.prime_dvd_prime_iff_eq
    (h.1 _ z).1 (h.1 _ v).1).mp dv).symm)

theorem apart.big (h:apart s S) (ne:S.Nonempty) : 43+s<∏q∈S,q:=by
  obtain ⟨p,hp⟩:=ne
  exact (h.1 _ hp).2.trans_le (Nat.le_of_dvd h.pos (dvd_prod_of_mem _ hp))

theorem apart.room (h:apart s S) (z:p∈S) (most:∀q∈S,q≤p)
    (len:(S.erase p).card*D≤s) : (∏q∈S.erase p,q)^D < p:=by
  let T:=S.erase p
  have sm:=h.sub (erase_subset p S)
  rcases T.eq_empty_or_nonempty with nil|ne
  · change (∏q∈T,q)^D<p
    rw [nil,prod_empty,one_pow]
    exact (h.1 p z).1.one_lt
  apply (Nat.pow_lt_pow_iff_left (card_pos.mpr ne).ne').mp
  calc
    _ = (∏q∈T,q)^(T.card*D):=by rw [←pow_mul,mul_comm D]
    _ ≤ (∏q∈T,q)^s:=Nat.pow_le_pow_right sm.pos len
    _ = ∏q∈T,q^s:=by rw [prod_pow]
    _ ≤ ∏_q∈T,(p-1):=by
      apply prod_le_prod
      intro q u
      obtain ⟨neq,mem⟩:=mem_erase.mp u
      have l:=h.2 q mem p z (lt_of_le_of_ne (most _ mem) neq)
      omega
    _ = (p-1)^T.card:=prod_const _
    _ < _:=Nat.pow_lt_pow_left (Nat.sub_lt (h.1 p z).1.pos Nat.one_pos) (card_pos.mpr ne).ne'

#print axioms apart.room

end Torus.Distribution.Rank
