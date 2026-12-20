import TorusFiveLate

/-! A split of three and two permits at most two nonzero exterior
    slopes from the larger class. A split of four and one permits one. -/
namespace Torus.Five.Profile.Board
open Torus.Pencil Test Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (P : Board T) {x y i j k b c : K}

def found (x b c : K) := ∃ i k, P.F x i=b ∧ (P.Z x i k:K)=c

theorem reach (f : ∀ i, P.F x i=b) (d : y ≠ x) {h : K}
    (a : P.found y b c) (ne : c ≠ h) :
    (c-h)/(y-x) ∈ (P.whole f).slants h := by
  obtain ⟨i,k,e,w⟩ := a
  rw [Band.slant]
  have E : ((index y i k).val:K)=y := by
    rw [← Int.cast_natCast,digits]
    simp [show (5:K) = 0 by decide]
  refine ⟨div_ne_zero (sub_ne_zero.mpr ne) (sub_ne_zero.mpr d),
    index y i k,P.Z y i k-rep h,?_,?_,?_⟩
  · simpa only [whole,E,cast_rep] using d
  · simp only [whole,P.code,e]
    ring
  simp only [whole,E,cast_rep,Int.cast_sub,w,div_mul_cancel₀ _ (sub_ne_zero.mpr d)]

variable {P : Board T} {f : ∀ i, P.F x i=b} {h l : K} {m : ℕ}

theorem Binary.present (q : P.Binary f h l m) (i : K) :
    (∃ k, (P.whole f).val i k=h) ∧ (∃ k, (P.whole f).val i k=l) := by
  have a := q.low
  have b := q.high
  constructor
  · obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (fiber ((P.whole f).val i) h).card by rw [q.more];omega)
    exact ⟨k,(mem_filter.mp hk).2⟩
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (fiber ((P.whole f).val i) l).card by rw [q.less];omega)
  exact ⟨k,(mem_filter.mp hk).2⟩

theorem Binary.found (q : P.Binary f h l m) : P.found x b h ∧ P.found x b l := by
  obtain ⟨⟨k,hk⟩,⟨u,hu⟩⟩ := q.present 0
  exact ⟨⟨0,k,f _,hk⟩,⟨0,u,f _,hu⟩⟩

theorem Binary.bound (q : P.Binary f h l m) (ht : Valid T) :
    m+((P.whole f).slants h).card ≤ 5 := by
  have w (i : K) : ∃ k, (P.whole f).val i k ≠ h := by
    obtain ⟨k,hk⟩ := (q.present i).2
    exact ⟨k,by rw [hk];exact q.diff⟩
  obtain ⟨i,hi⟩ := (P.whole f).limit_slants ht w (fun u => by rw [Band.mass,q.more];exact q.low)
  rwa [Band.mass,q.more] at hi

#print axioms Binary.bound
#print axioms reach
end Torus.Five.Profile.Board
