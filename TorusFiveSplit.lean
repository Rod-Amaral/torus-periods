import TorusFiveTwoSeen

/-! A varying block facing a constant block, when the fourth digit
    is fixed on each row of the common second digit. -/
namespace Torus.Five.Profile.Board
open Torus.Pencil Test Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (P : Board T) {x y i j k b c : K}

variable {h l : K}

def selectedRows (ht : Valid T) (act : P.active y) (b c : K) :
    Cluster T 2 (rep P.a+5*rep b) :=
  (P.second ht act b).child (by decide) c

theorem sees (ht : Valid T) (act : P.active y) (diff : x ≠ y)
    (u : P.found x b h) (c : K) : (P.selectedRows ht act b c).sees x h := by
  obtain ⟨i,k,e,w⟩ := u
  have E : ((index x i k).val:K)=x := by
    rw [← Int.cast_natCast,digits]
    simp [show (5:K) = 0 by decide]
  refine ⟨index x i k,P.Z x i k-rep c,⟨?_,?_⟩,E,?_⟩
  · rw [E];exact diff
  · rw [P.code,e]
    change rep P.a+5*(rep b+5*P.Z x i k)=rep P.a+5*rep b+25*(rep c+(P.Z x i k-rep c))
    ring
  rw [Int.cast_sub,cast_rep,w]
  rfl

theorem distinct (ht : Valid T) (act : P.active y) (st : (P.section1 y b).StableAt (P.A y))
    (diff : x ≠ y) (u : P.found x b h) (v : P.found x b l) (d : h ≠ l)
    (p : P.found y b c) :
    h ≠ c ∧ l ≠ c ∧ (P.selectedRows ht act b c).rows.card ≤ 3 := by
  obtain ⟨i,k,eq,m⟩ := p
  have hi : i ∈ (P.selectedRows ht act b c).rows :=
    mem_filter.mpr ⟨P.rows_mem.mpr eq,(P.active_row ht act i k).symm.trans m⟩
  have q : (P.selectedRows ht act b c).fixed (P.B y b) :=
    (P.second ht act b).selected (by decide) _ st
  exact q.two_seen ht hi (P.sees ht act diff u c) (P.sees ht act diff v c) d

theorem two_found (ht : Valid T) (act : P.active y) (st : (P.section1 y b).StableAt (P.A y))
    (f : ∀ i, P.F x i=b) : ∃ c d, c ≠ d ∧ P.found y b c ∧ P.found y b d := by
  obtain ⟨j,hj⟩ := P.different act b
  have xy : x ≠ y := fun e => hj (e ▸ f j)
  obtain ⟨h,l,m,q⟩ := P.two_values ht f hj
  have size := P.majority ht f y
  obtain ⟨i,hi⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0<4) size)
  have p : P.found y b (P.A y i) := ⟨i,0,(mem_filter.mp hi).2,rfl⟩
  have small := (P.distinct ht act st xy q.found.1 q.found.2 q.diff.symm p).2.2
  by_contra! no
  have all : fiber (P.F y) b ⊆ (P.selectedRows ht act b (P.A y i)).rows := by
    intro k hk
    have e : P.A y k=P.A y i := by
      by_contra ne
      exact no _ _ ne ⟨k,0,(mem_filter.mp hk).2,rfl⟩ p
    exact mem_filter.mpr ⟨hk,e⟩
  have := card_le_card all
  omega

#print axioms distinct
#print axioms two_found
end Torus.Five.Profile.Board
