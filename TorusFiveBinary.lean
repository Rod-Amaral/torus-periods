import TorusFiveWhole

/-! Small frequency consequences of excluding inclined triples. -/
namespace Torus.Five.Profile.Test
open Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {f : K → K} {b : K}

theorem split_count (h : Clean f) (lo : 3 ≤ (fiber f b).card)
    (hi : (fiber f b).card < 5) :
    ∃ c, c ≠ b ∧ (fiber f b).card + (fiber f c).card = 5 := by
  have ok : opts.all (fun r => entries.all (fun x =>
      decide (r.get x < 3) || decide (5 ≤ r.get x) || entries.any (fun z =>
        decide (z ≠ x) && decide (r.get x + r.get z = 5)))) = true := by
    decide +kernel
  have inc : ∀ z : K, z ∈ entries := by decide +kernel
  have e := List.all_eq_true.mp (List.all_eq_true.mp ok _ (in_list h)) _ (inc b)
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,
    vector_get] at e
  obtain ⟨z,_,p⟩ := e.resolve_left (by omega)
  exact ⟨z,p⟩

theorem single_exceptions (h : Clean f) (u : ∀ c, c ≠ b → (fiber f c).card ≤ 1) :
    4 ≤ (fiber f b).card := by
  have ok : opts.all (fun r => entries.all (fun x =>
      decide (4 ≤ r.get x) || entries.any (fun z =>
        decide (z ≠ x) && decide (2 ≤ r.get z)))) = true := by
    decide +kernel
  have inc : ∀ z : K, z ∈ entries := by decide +kernel
  have e := List.all_eq_true.mp (List.all_eq_true.mp ok _ (in_list h)) _ (inc b)
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,
    vector_get] at e
  refine e.resolve_right ?_
  rintro ⟨z,_,ne,large⟩
  have := u z ne
  omega

#print axioms split_count
#print axioms single_exceptions
end Torus.Five.Profile.Test

namespace Torus.Five.Profile.Board
open Torus.Pencil Test Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (P : Board T) {x y i j k b c : K}

structure Binary (f : ∀ i, P.F x i=b) (h l : K) (m : ℕ) : Prop where
  diff : l ≠ h
  low : 3 ≤ m
  high : m < 5
  more : ∀ u, (fiber ((P.whole f).val u) h).card = m
  less : ∀ u, (fiber ((P.whole f).val u) l).card = 5-m

theorem two_values (ht : Valid T) (f : ∀ i, P.F x i=b) (ne : P.F y j ≠ b) :
    ∃ h l m, P.Binary f h l m := by
  obtain ⟨t,h,size,lt,eq⟩ := P.together ht f ne
  obtain ⟨l,diff,sum⟩ := split_count ((P.whole f).clean ht t) size lt
  exact ⟨h,l,_,diff,size,lt,fun u => eq u h,fun u => by rw [eq u];omega⟩

#print axioms two_values
end Torus.Five.Profile.Board
