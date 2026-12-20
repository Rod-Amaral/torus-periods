import TorusFiveScan3
import TorusFiveScan4

/-! No true profile is removed by the partial tests in the row scan. -/
namespace Torus.Five.Profile.Test
open Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {f : K → V}

theorem blank (y : K) : emptyV.get y=0 := by revert y;decide +kernel

theorem starts {r : V} (hr : r ∈ shortRows) (ha : 3 ≤ r.get 0)
    (hb : 0 < r.get 1) : scan r=true := by
  have t : shortRows.all (fun v => decide (3 ≤ v.get 0 → 0 < v.get 1 →
      v=one 3 ∨ v=one 4)) = true := by decide +kernel
  have u := of_decide_eq_true (List.all_eq_true.mp t _ hr) ha hb
  rcases u with rfl|rfl
  · exact scan3
  exact scan4

theorem passed (h : Legal f) (choices : ∀ i, f i ∈ shortRows)
    (a : 3 ≤ (f 0).get 0) (b : 0 < (f 0).get 1) :
    win (f 0) (f 1) (f 2) (f 3) (f 4) = true := by
  have H := run h
  have first : test (f 0) (f 1) (f 2) emptyV emptyV = true := by
    refine List.all_eq_true.mpr (fun s hs => List.all_eq_true.mpr (fun t ht => ?_))
    simp only [blank]
    exact (shrink (List.all_eq_true.mp (List.all_eq_true.mp H s hs) t ht)).1
  have second : test (f 0) (f 1) (f 2) (f 3) emptyV = true := by
    refine List.all_eq_true.mpr (fun s hs => List.all_eq_true.mpr (fun t ht => ?_))
    simp only [blank]
    exact (shrink (List.all_eq_true.mp (List.all_eq_true.mp H s hs) t ht)).2
  have ok := starts (choices 0) a b
  unfold scan at ok
  have q := List.all_eq_true.mp (List.all_eq_true.mp ok _ (choices 1)) _ (choices 2)
  simp only [first,Bool.not_true,Bool.false_or] at q
  have m := List.all_eq_true.mp q _ (choices 3)
  simp only [second,Bool.not_true,Bool.false_or] at m
  have w := List.all_eq_true.mp m _ (choices 4)
  simpa only [H,Bool.not_true,Bool.false_or] using w

theorem decode (h : win (f 0) (f 1) (f 2) (f 3) (f 4) = true)
    (cap : ∀ u, totalV (column (f 0) (f 1) (f 2) (f 3) (f 4) u) ≤ 17)
    (ne : ¬ (f 0=one 3 ∧ ∀ i, i ≠ 0 → f i=sideV)) :
    ∃ x y, x ≠ y ∧ goodPair (column (f 0) (f 1) (f 2) (f 3) (f 4) x)
      (column (f 0) (f 1) (f 2) (f 3) (f 4) y) := by
  simp only [win,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at h
  rcases h with ((⟨u,_,w⟩|⟨a,b,c,d,e⟩)|⟨x,_,y,_,z⟩)
  · exact (not_lt.mpr (cap u) w).elim
  · apply (ne _).elim
    refine ⟨a,fun i hi => ?_⟩
    have q : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by clear hi;revert i;decide +kernel
    rcases q.resolve_left hi with rfl|rfl|rfl|rfl <;> assumption
  exact ⟨x,y,z⟩

#print axioms passed
#print axioms decode
end Torus.Five.Profile.Test
