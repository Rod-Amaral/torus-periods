import TorusFiveEvery

/-! A constant second digit in a block and a different digit elsewhere
    force the third digits to have identical frequencies in the five rows. -/
namespace Torus.Five.Profile.Board
open Torus.Pencil Test Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (P : Board T) {x y i j k b c : K}

def whole (f : ∀ i, P.F x i=b) : Band T 0 where
  le := by decide
  a := rep P.a+5*rep b
  t := rep x
  idx := index x
  Z := P.Z x
  loc := digits x
  code := fun i k => by rw [P.code,f];ring

theorem elsewhere (f : ∀ i, P.F x i=b) (ne : P.F y j ≠ b) :
    ∃ t v, (P.whole f).From t v := by
  refine ⟨index y j 0,rep (P.F y j)-rep b+5*P.Z y j 0,?_,?_,?_⟩
  · have d : y ≠ x := fun e => ne (e ▸ f j)
    change ((index y j 0).val:K) ≠ (rep x:K)
    rw [← Int.cast_natCast,digits]
    simpa [show (5:K) = 0 by decide] using d
  · simp [show (5:K) = 0 by decide,sub_ne_zero.mpr ne]
  · rw [P.code]
    simp only [whole]
    ring

theorem varies (ht : Valid T) (f : ∀ i, P.F x i=b) (a : K) :
    ∃ i k, (P.whole f).val i k ≠ a := by
  obtain ⟨u,v,h⟩ := every125 ht x ((P.whole f).a+25*rep a)
  refine ⟨u,v,fun e => h ?_⟩
  change ((T ((P.whole f).idx u v)).val:ℤ) ≡ _ [ZMOD 125]
  rw [(P.whole f).code,Int.modEq_iff_dvd]
  obtain ⟨r,hr⟩ := five_dvd ((P.whole f).Z u v-rep a) (by
    rw [Int.cast_sub,cast_rep,sub_eq_zero];exact e)
  exact ⟨-r,by linear_combination -25*hr⟩

theorem together (ht : Valid T) (f : ∀ i, P.F x i=b) (ne : P.F y j ≠ b) :
    ∃ t h, 3 ≤ (fiber ((P.whole f).val t) h).card ∧
       (fiber ((P.whole f).val t) h).card < 5 ∧
       ∀ u z, (fiber ((P.whole f).val u) z).card =
         (fiber ((P.whole f).val t) z).card := by
  obtain ⟨_,_,other⟩ := P.elsewhere f ne
  obtain ⟨t,h,size,eq⟩ := (P.whole f).same_counts ht other
  refine ⟨t,h,size,?_,eq⟩
  obtain ⟨u,k,d⟩ := P.varies ht f h
  rw [← eq u h]
  have sub : fiber ((P.whole f).val u) h ⊂ (univ : Finset K) :=
    ⟨subset_univ _,fun e => d (mem_filter.mp (e (mem_univ k))).2⟩
  simpa [ZMod.card] using card_lt_card sub

#print axioms together
end Torus.Five.Profile.Board
