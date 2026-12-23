import TorusFiveDensityBlock
namespace Torus.Distribution
open Finset
variable {N Y K D d m p q r n t:ℕ} {S T:Finset ℕ}

theorem mass_blocks (D:ℕ) (pd:1<D) (t:ℕ) :
    ∃ S:Finset ℕ,(∀ p∈S,p.Prime ∧ D<p) ∧ ∀ N:ℕ,(∀ p∈S,p∣N) → t*N≤2*mass S N := by
  induction t with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ t ih =>
    obtain ⟨S,good,v⟩ := ih
    obtain ⟨T,large,w⟩ := one_block (D+S.sup id) (by omega)
    have dis : Disjoint S T := disjoint_left.mpr fun p hp ht => by
      have g : p≤S.sup id := le_sup (f:=id) hp
      have := (large _ ht).2
      omega
    refine ⟨S∪T,?_,?_⟩
    · intro p hp
      rcases mem_union.mp hp with g|g
      · exact good _ g
      obtain ⟨r,k⟩ := large _ g
      exact ⟨r,by omega⟩
    intro N dv
    have a := v N (fun _ h => dv _ (mem_union_left T h))
    have b := w N (fun _ h => dv _ (mem_union_right S h))
    rw [mass,sum_union dis,Nat.succ_mul]
    unfold mass at a b
    omega

def hit (p m:ℕ) := if p∣m then 1 else 0

theorem pair_hits (hp:p.Prime) (hq:q.Prime) (dp:p∣N) (dq:q∣N) :
    N*(∑ m∈upto N,hit p m*hit q m)≤N/p*(N/q)+(if p=q then N*(N/p) else 0) := by
  by_cases e:p=q
  · subst q
    have eq (m:ℕ) : hit p m * hit p m = if p∣m then 1 else 0 := by unfold hit;split <;> simp
    simp only [eq,←card_filter,hits,↓reduceIte]
    exact Nat.le_add_left _ _
  have g : ∀ m:ℕ,p∣m ∧ q∣m ↔ p*q∣m := by
    intro m
    exact ⟨fun h => ((Nat.coprime_primes hp hq).mpr e).mul_dvd_of_dvd_of_dvd h.1 h.2,
      fun h => ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩⟩
  have count : (∑ m∈upto N,hit p m*hit q m) = N/(p*q) := by
    rw [←hits,card_filter]
    apply sum_congr rfl
    intro m _
    simp only [hit,←g]
    by_cases u:p∣m <;> by_cases v:q∣m <;> simp [u,v]
  rw [count,ite_eq_right e,add_zero]
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hp.pos hq.pos)
  rw [mul_left_comm,mul_mul_mul_comm p q (N/p) (N/q),
    Nat.mul_div_cancel' dp,Nat.mul_div_cancel' dq]
  exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)

#print axioms mass_blocks
#print axioms pair_hits
end Torus.Distribution
