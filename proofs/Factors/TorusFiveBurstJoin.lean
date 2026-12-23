import TorusFiveBurstPower
import TorusFiveTailPrimes
import TorusFiveFirstTail
namespace Torus.Distribution
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a b x y : ℕ} {S T:Finset ℕ}




variable {i j u v:ℕ}
theorem small_join (pk:0<k) (hr:1<r) (pr:p.Prime) (early:firstFull r≤r^96)
    (power:r^(96*k)<p) (le:r*p≤N) : r*p∈smallFirst k N := by
  let _ : Fact p.Prime:=⟨pr⟩
  have two:2*r<p := lt_of_le_of_lt ((Nat.mul_le_mul_right _ hr).trans
    ((le_of_eq (pow_two r).symm).trans (Nat.pow_le_pow_right (by omega) (by omega)))) power
  have odd:2<p:=by omega
  have cheap:firstFull r<p:=lt_of_le_of_lt
    (early.trans (Nat.pow_le_pow_right (by omega) (by omega))) power
  have pos:=first_pos r
  have cp:(r*firstFull r).Coprime p := (pr.coprime_iff_not_dvd.mpr fun d=>by
    rcases pr.dvd_mul.mp d with h|h
    · have:=Nat.le_of_dvd (by omega:0<r) h;omega
    have:=Nat.le_of_dvd pos h;omega).symm
  have eq:=le_antisymm (tau_bound _ _) ((tau_isGreatest hr pos).2 (first_least hr).1.2)
  have e:=Transfer.product r (firstFull r) 1 2 0 Nat.one_pos (by omega) pos cp
    (p:=p) (by simpa only [eq,zero_add,pow_one] using two.le)
    (by rw [pow_one];exact Strips.prime_full odd)
  rw [pow_one,eq] at e
  have a:1<r*p:=pr.one_lt.trans_le (Nat.le_mul_of_pos_left _ (by omega))
  have g:0<firstFull r*p^2 := by have:=pr.pos;positivity
  have z:firstFull (r*p)≤firstFull r*p^2:=(first_least a).2
    ⟨g,(e.trans (by ring:p*(2*r)=2*(r*p))) ▸ (tau_isGreatest a g).1⟩
  refine mem_filter.mpr ⟨mem_upto.mpr ⟨by omega,le⟩,a,?_⟩
  calc
    _ ≤ (firstFull r*p^2)^k:=Nat.pow_le_pow_left z _
    _ ≤ p*p^(2*k) := by
      rw [mul_pow,←pow_mul]
      exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left early _).trans (by rw [←pow_mul];exact power.le))
    _ = p^(2*k+1) := (pow_succ' _ _).symm
    _ ≤ _ := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by omega:0<r)) _

theorem early_interval (hi:3 ≤ i) :
    ∃ S:Finset ℕ,(∀r∈S,4^(i-1)<r ∧ r≤4^i ∧ firstFull r≤r^96) ∧ 4^i≤2*S.card := by
  let S:=(upto (4^i)) \ ((upto (4^(i-1))) ∪ lateWidths 96 (4^i))
  have pay:=early (by decide:1<8) (le_trans (by decide:8^2≤4^3)
    (Nat.pow_le_pow_right (by decide) hi))
  refine ⟨S,?_,?_⟩
  · intro r hr
    obtain ⟨a,b⟩:=mem_sdiff.mp hr
    obtain ⟨pos,le⟩:=mem_upto.mp a
    refine ⟨lt_of_not_ge (fun e=>b (mem_union_left _ (mem_upto.mpr ⟨pos,e⟩))),le,
      le_of_not_gt (fun e=>b (mem_union_right _ (mem_filter.mpr ⟨a,e⟩)))⟩
  have v:upto (4^i)⊆S∪((upto (4^(i-1)))∪lateWidths 96 (4^i)):=by
    intro x h
    by_cases ne:x∈(upto (4^(i-1)))∪lateWidths 96 (4^i)
    · exact mem_union_right _ ne
    exact mem_union_left _ (mem_sdiff.mpr ⟨h,ne⟩)
  have u:=(card_le_card v).trans (card_union_le _ _)
  have w:=card_union_le (upto (4^(i-1))) (lateWidths 96 (4^i))
  rw [size_upto] at u w
  have t:4^i=4^(i-1)*4:=by rw [←pow_succ,Nat.sub_add_cancel (by omega:1≤ i)]
  norm_num at pay
  omega

#print axioms early_interval
#print axioms small_join
end Torus.Distribution
