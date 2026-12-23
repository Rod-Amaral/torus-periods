import TorusFiveBurstCross
import TorusFiveBurstLower
namespace Torus.Distribution
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a b x y : ℕ} {S T:Finset ℕ}



def toll := 28^14 + 2^14*64^14

theorem single_sq (r:ℕ) : (r.descFactorial 7)^2 ≤ 28^14+2^14*r.descFactorial 14 := by
  apply (Nat.pow_le_pow_left (Nat.descFactorial_le_pow r 7) 2).trans
  rw [←pow_mul]
  change r^14 ≤ _
  by_cases small:r≤28
  · exact (Nat.pow_le_pow_left small _).trans (Nat.le_add_right _ _)
  have f:r≤2*(r+1-14):=by omega
  apply (Nat.pow_le_pow_left f 14).trans
  rw [mul_pow]
  exact (Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial r 14)).trans (Nat.le_add_left _ _)

theorem Packet.square (pd:64≤D) (g:Packet D S) (N:ℕ) :
    (∑m∈upto N,((score S m).descFactorial 7)^2)≤toll*N := by
  apply (sum_le_sum (s:=upto N) (fun m _=>single_sq (score S m))).trans
  rw [sum_add_distrib,←mul_sum,sum_const,size_upto,smul_eq_mul]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hitsK_upper (by omega:1<D) g.1 14 N))
    _).trans_eq (by unfold toll;ring)

theorem Packet.zero (pd:64≤D) (g:Packet D S) (hm:1<m) (hn:0<n) (h:tau m n=2*m)
    (low:2*n≤m^2*D) : (score S m).descFactorial 7=0 := by
  apply Nat.descFactorial_eq_zero_iff_lt.mpr
  obtain ⟨k,eq⟩:=Stack.required (by omega) hn h
  rw [eq] at low
  have sm:=Nat.le_of_mul_le_mul_left low (show 0<m^2 by positivity)
  have pk:0<k:=Nat.pos_of_mul_pos_left (show 0<m^2*k by rw [←eq];positivity)
  let A:=S.filter (fun p=>p∣m)
  have fine (p:ℕ) (u:p∈A) : p∈Stack.tight m n (D^32) ∧ D≤p := by
    obtain ⟨s,d⟩:=mem_filter.mp u
    obtain ⟨pr,lt,b⟩:=g.1 p s
    have nd:¬p∣k:=fun c=>lt.not_ge ((Nat.le_of_dvd pk c).trans sm)
    have f:=congrArg (fun t:ℕ=>t.factorization p) eq
    simp only [Nat.factorization_mul (by decide:2≠0) hn.ne',Nat.factorization_mul
      (pow_ne_zero 2 (by omega:m≠0)) pk.ne',Nat.factorization_pow,add_apply,smul_apply,smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd nd] at f
    exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,d,by omega⟩,
      by omega,b⟩,by omega⟩,lt.le⟩
  have cut:(D^32)^2<(2*D)^(2^6):=by
    rw [←pow_mul]
    exact Nat.pow_lt_pow_left (by omega:D<2*D) (by decide:32*2≠0)
  exact Nat.lt_succ_of_le (Stack.limited hm hn h
    (by exact le_trans (by omega:2≤D) (Nat.le_pow (by decide))) fine cut)

#print axioms Packet.square
#print axioms Packet.zero
end Torus.Distribution
