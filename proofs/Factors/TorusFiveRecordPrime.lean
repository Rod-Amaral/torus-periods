import TorusFiveRecordDyadic
namespace Torus.Distribution
open Finset
variable {N Y K D d m p q r n t:ℕ} {S T:Finset ℕ}
variable {k a u x b:ℕ}

theorem binom_bill (hn:0<n) (sq:2*n≤b^2)
    (bound:∀ p∈n.centralBinom.primeFactors,p≤2^a) :
    n.centralBinom ≤ (2*n)^b*4^(2^a) := by
  let S:=n.centralBinom.primeFactors
  have sm : S.filter (·≤b)⊆upto b := fun _ h => mem_upto.mpr
    ⟨(Nat.mem_primeFactors.mp (mem_filter.mp h).1).1.pos,(mem_filter.mp h).2⟩
  have big : S.filter (fun p => ¬p≤b)⊆primesUp (2^a) :=
    fun p h => up_iff.mpr ⟨(Nat.mem_primeFactors.mp (mem_filter.mp h).1).1,bound p (mem_filter.mp h).1⟩
  let f (p:ℕ) := p^(n.centralBinom.factorization p)
  have pay : (∏ p ∈ S with p≤b,f p) ≤ (2*n)^b := by
    refine le_trans (b:=∏ _p∈S with _p≤b,2*n) (prod_le_prod fun _ _ => factor_small hn _) ?_
    rw [prod_const]
    apply Nat.pow_le_pow_right (by positivity)
    simpa [size_upto] using card_le_card sm
  have rest : (∏ p ∈ S with ¬p≤b,f p) ≤ 4^(2^a) := by
    apply le_trans _ (dyadic_product a)
    apply le_trans _ (prod_le_prod_of_subset_of_one_le big fun _ h _ => (up_iff.mp h).1.pos)
    apply prod_le_prod
    intro p h
    obtain ⟨_,gt⟩ := mem_filter.mp h
    have low := Nat.pow_lt_pow_left (lt_of_not_ge gt) (by decide : 2≠0)
    have hlt : n.centralBinom.factorization p < 2 := by
      by_contra! h
      have q := (Nat.pow_le_pow_right (show 0<p by omega) h).trans (factor_small hn p)
      omega
    simpa using Nat.pow_le_pow_right (show 0<p by omega) (show n.centralBinom.factorization p≤1 by omega)
  have eq : n.centralBinom=∏ p∈S,f p :=
    Nat.prod_primeFactors_pow_factorization (Nat.centralBinom_pos n).ne'
  rw [eq,←prod_filter_mul_prod_filter_not S (·≤b) f]
  exact Nat.mul_le_mul pay rest

theorem octave (hk:6≤k) : ∃ p:ℕ,p.Prime ∧ 4^k < 8*p ∧ p ≤ 4^k := by
  let n := 2^(2*k-1)
  have eq : 2*n=4^k := by
    rw [show 4=2^2 by decide,←pow_mul]
    unfold n
    rw [←pow_succ',Nat.sub_add_cancel (by omega)]
  have lt : 4096≤4^k := Nat.pow_le_pow_right (by decide : 0<4) hk
  have hn : 4≤n := by omega
  have sq : 2*n=(2^k)^2 := by rw [eq,←pow_mul,mul_comm k,pow_mul,show 2^2=4 by decide]
  have small : 8*k≤2^k := by
    clear lt eq hn sq n
    induction k,hk using Nat.le_induction with
    | base => decide
    | succ k h ih => rw [pow_succ];omega
  have l : 2*(k*2^k) + 2*2^(2*k-3) ≤ n := by
    have e : 2^2*2^(2*k-3)=n := by rw [←pow_add,show 2+(2*k-3)=2*k-1 by omega]
    have v := Nat.mul_le_mul_right (2^k) small
    rw [←pow_two] at v
    rw [←sq] at v
    norm_num at e
    rw [mul_assoc] at v
    omega
  by_contra! no
  have bound : ∀ p∈n.centralBinom.primeFactors,p≤2^(2*k-3) := by
    intro p h
    obtain ⟨hp,d,z⟩ := Nat.mem_primeFactors.mp h
    have x := Nat.pow_le_pow_right hp.pos (hp.factorization_pos_of_dvd z d)
    rw [pow_one] at x
    have hi := (x.trans (factor_small (by omega:0<n) p)).trans_eq eq
    have u : 8*p≤4^k := le_of_not_gt (fun b => hi.not_gt (no p hp b))
    have ev : 4^k=2^3*2^(2*k-3) := by
      rw [←pow_add,show 3+(2*k-3)=2*k by omega,pow_mul,show 2^2=4 by decide]
    rw [ev] at u
    exact Nat.le_of_mul_le_mul_left u (by decide)
  have cost := binom_bill (by omega:0<n) sq.le bound
  apply (binom_lower hn).not_ge (cost.trans ?_)
  rw [eq,show 4=2^2 by decide,←pow_mul,←pow_mul,←pow_mul,←pow_add]
  exact Nat.pow_le_pow_right (by decide) l

#print axioms octave
end Torus.Distribution
