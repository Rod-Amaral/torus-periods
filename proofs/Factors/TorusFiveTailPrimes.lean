import TorusFiveTailUpper
namespace Torus.Distribution
open Finset
variable {N Y K D d m p q r n t:ℕ} {S T:Finset ℕ}
variable {k a u x b:ℕ}

theorem enough_primes (ha:6≤a) : ∃ S:Finset ℕ,
    (∀ p∈S,p.Prime ∧ 2^a<p ∧ p≤4^a) ∧ 4^a<8*a*S.card := by
  let n:=2^(2*a-1)
  have eq : 2*n=4^a := by
    rw [show 4=2^2 by decide,←pow_mul]
    unfold n
    rw [←pow_succ',Nat.sub_add_cancel (by omega)]
  have lt : 4096≤4^a := Nat.pow_le_pow_right (by decide : 0<4) ha
  have hn : 4≤n := by omega
  have small : 8*a≤2^a := by
    clear lt eq hn n
    induction a,ha using Nat.le_induction with
    | base => decide
    | succ k h ih => rw [pow_succ];omega
  let S:=n.centralBinom.primeFactors
  have v : n.centralBinom ≤ (4^a)^S.card := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization (Nat.centralBinom_pos n).ne']
    rw [←prod_const]
    apply prod_le_prod
    intro p _
    exact (factor_small (by omega:0<n) p).trans_eq eq
  have more := (binom_lower hn).trans_le v
  rw [show 4=2^2 by decide,←pow_mul,←pow_mul] at more
  have big := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp more
  have sub : S.filter (·≤2^a) ⊆ upto (2^a) := fun _ h => mem_upto.mpr
    ⟨(Nat.mem_primeFactors.mp (mem_filter.mp h).1).1.pos,(mem_filter.mp h).2⟩
  have first := card_le_card sub
  rw [size_upto] at first
  refine ⟨S.filter (fun p => ¬p≤2^a),?_,?_⟩
  · intro p h
    obtain ⟨w,no⟩ := mem_filter.mp h
    obtain ⟨hp,d,z⟩ := Nat.mem_primeFactors.mp w
    have x := Nat.pow_le_pow_right hp.pos (hp.factorization_pos_of_dvd z d)
    rw [pow_one] at x
    exact ⟨hp,lt_of_not_ge no,(x.trans (factor_small (by omega:0<n) p)).trans_eq eq⟩
  have low := Nat.mul_le_mul (show 8*a≤2^a from small) first
  rw [←pow_two,←pow_mul,mul_comm a,pow_mul,show 2^2=4 by decide] at low
  rw [←card_filter_add_card_filter_not (s:=S) (·≤2^a),mul_add] at big
  rw [mul_assoc] at low ⊢
  omega

#print axioms enough_primes
end Torus.Distribution
