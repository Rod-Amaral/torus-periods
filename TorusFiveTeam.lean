import TorusFiveReady

/-! The two frequencies supply the groups required for the three-block test. -/
namespace Torus.Five.Profile.Board
open Torus.Pencil Test Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (P : Board T) {x y i j k b c : K}

def atSecond (b : K) := prefixLayer T (rep P.a+5*rep b)

theorem covered (f : P.solid b x) (c i : K) :
    (P.whole f).mass c i ≤ ((P.atSecond b).group x c i).card := by
  rw [← Band.batch_card]
  apply card_le_card
  intro t ht
  obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
  have E : ((T (index x i k)).val:ℤ)-(rep P.a+5*rep b)=25*P.Z x i k := by
    rw [P.code,f i]
    ring
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,⟨_,E⟩⟩,⟨rep k,?_⟩,?_⟩
  · change ((index x i k).val:ℤ)-(rep x+5*rep i)=_
    rw [digits]
    ring
  change (((((T (index x i k)).val:ℤ)-(rep P.a+5*rep b))/25:ℤ):K)=c
  rw [E,Int.mul_ediv_cancel_left _ (by decide : (25:ℤ) ≠ 0)]
  exact (mem_filter.mp hk).2

variable {P : Board T} {f : P.solid b x} {h l : K} {m : ℕ}

theorem Binary.marked (q : P.Binary f h l m) : (P.atSecond b).Marked x h := by
  have big (i : K) : 3 ≤ ((P.atSecond b).group x h i).card :=
    le_trans (by rw [Band.mass,q.more];exact q.low) (P.covered f h i)
  exact ⟨fun i => (by decide : 2 ≤ 3).trans (big i),0,big 0⟩

theorem Binary.ready (q : P.Binary f h l m) (ht : Valid T) : (P.atSecond b).Ready x h := by
  apply (P.atSecond b).ready ht rfl q.marked.1 _ q.diff
  intro i
  apply card_pos.mp
  apply lt_of_lt_of_le _ (P.covered f l i)
  rw [Band.mass,q.less]
  have := q.high
  omega

theorem Binary.both (q : P.Binary f h l m) (ht : Valid T) (small : m ≤ 3)
    (e : c=h ∨ c=l) : (P.atSecond b).Ready x c := by
  rcases e with rfl|rfl
  · exact q.ready ht
  apply (P.atSecond b).ready ht rfl _ (fun k => (P.atSecond b).any_row q.marked.1 k) q.diff.symm
  intro i
  apply le_trans _ (P.covered f _ i)
  rw [Band.mass,q.less]
  omega

#print axioms Binary.ready
#print axioms Binary.both
end Torus.Five.Profile.Board
