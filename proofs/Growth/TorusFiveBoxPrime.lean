import TorusFiveBoxSieve
namespace Torus.Distribution
open Finset
variable {k m:ℕ}

theorem fresh (hk:6≤k) (hm:0<m) (smallM:m≤2^(2^(2*k-3))) :
    ∃ p:ℕ,p.Prime ∧ 4^(k-2)<p ∧ p ≤ 4^k ∧ Nat.Coprime p m := by
  let n := 2^(2*k-1)
  have eq : 2*n=4^k := by
    rw [show 4=2^2 by decide,←pow_mul]
    unfold n
    rw [←pow_succ',Nat.sub_add_cancel (by omega)]
  have lt : 4096≤4^k := Nat.pow_le_pow_right (by decide : 0<4) hk
  have hn : 4≤n := by omega
  have sq : 2*n=(2^k)^2 := by rw [eq,←pow_mul,mul_comm k,pow_mul,show 2^2=4 by decide]
  have small : 8*k≤2^k := by
    clear smallM lt eq hn sq n
    induction k,hk using Nat.le_induction with
    | base => decide
    | succ k h ih => rw [pow_succ];omega

  have l : 2*(k*2^k) + (2*2^(2*k-4) + 2^(2*k-3)) ≤ n := by
    have e : 2^2*2^(2*k-3)=n := by rw [←pow_add,show 2+(2*k-3)=2*k-1 by omega]
    have w : 2*2^(2*k-4)=2^(2*k-3) := by rw [←pow_succ',show 2*k-4+1=2*k-3 by omega]
    have v := Nat.mul_le_mul_right (2^k) small
    rw [←pow_two] at v
    rw [←sq] at v
    norm_num at e
    rw [mul_assoc] at v
    omega
  by_contra! no
  have bound : ∀ p∈n.centralBinom.primeFactors,p≤2^(2*k-4) ∨ p∣m := by
    intro p h
    obtain ⟨hp,d,z⟩ := Nat.mem_primeFactors.mp h
    have x := Nat.pow_le_pow_right hp.pos (hp.factorization_pos_of_dvd z d)
    rw [pow_one] at x
    have hi := (x.trans (factor_small (by omega:0<n) p)).trans_eq eq
    by_cases v:p≤2^(2*k-4)
    · exact Or.inl v
    have low:4^(k-2)<p:=by
      rw [show 4=2^2 by decide,←pow_mul,show 2*(k-2)=2*k-4 by omega]
      omega
    exact Or.inr (by by_contra b; exact no p hp low hi (hp.coprime_iff_not_dvd.mpr b))
  have cost := exclude_bill hm (by omega:0<n) sq.le bound
  apply (binom_lower hn).not_ge (cost.trans ((Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ smallM)).trans ?_))
  rw [eq,show 4=2^2 by decide,←pow_mul,←pow_mul,←pow_mul,←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) l

#print axioms fresh
end Torus.Distribution
