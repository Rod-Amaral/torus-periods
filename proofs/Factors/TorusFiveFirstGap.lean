import TorusFiveFirstTail
namespace Torus.Distribution
open Finset
variable {N Y K D d m p q r n t:ℕ} {S T:Finset ℕ}
open scoped Classical

def closeToFull (k m:ℕ) := 1<m ∧ ∃ P, SetPeriod m P ∧ P ≤ (firstFull m)^k

theorem separation_bound {k:ℕ} (pk:0<k) (pd:1<D) (h:scaleTop (130*((12*D*k)*D))≤N) :
    D*((upto N).filter (closeToFull k)).card ≤ 6*N := by
  have pos : 0<D := by omega
  have large := small_rare pd (show 0<12*D*k by positivity) h
  have l : D≤(12*D*k)*D := Nat.le_mul_of_pos_left _ (by positivity)
  have f : scaleTop (130*D) ≤ N := by
    refine le_trans ?_ h
    exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 130 l))
  have small := early pd (index_much pd f).1
  have sub : (upto N).filter (closeToFull k) ⊆ lateWidths (12*D) N ∪ exceptional (12*D*k) N := by
    intro m hm
    obtain ⟨mem,hi,P,per,le⟩ := mem_filter.mp hm
    by_cases v:m^(12*D)<firstFull m
    · exact mem_union_left _ (mem_filter.mpr ⟨mem,v⟩)
    apply mem_union_right
    apply mem_filter.mpr
    refine ⟨mem,hi,P,per,le.trans ?_⟩
    rw [pow_mul]
    exact Nat.pow_le_pow_left (le_of_not_gt v) _
  have x := Nat.mul_le_mul_left D ((card_le_card sub).trans (card_union_le _ _))
  rw [mul_add] at x
  omega

theorem separation {k:ℕ} (pk:0<k) (D:ℕ) :
    ∃ B:ℕ,∀ N:ℕ,B≤N → D*((upto N).filter (closeToFull k)).card ≤ N := by
  let d := 6*D+2
  refine ⟨scaleTop (130*((12*d*k)*d)),?_⟩
  intro N hn
  have v := separation_bound pk (by unfold d;omega:1<d) hn
  unfold d at v
  rw [add_mul,mul_assoc] at v
  omega

#print axioms separation_bound
#print axioms separation
end Torus.Distribution
