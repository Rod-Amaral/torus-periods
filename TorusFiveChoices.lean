import TorusFiveTest

/-! The 55 allowable count vectors include every row without an inclined triple. -/
namespace Torus.Five.Profile.Test
open Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {f : K → K}

def tally (z a b c d e : K) :=
  (if a=z then 1 else 0) + (if b=z then 1 else 0) + (if c=z then 1 else 0) +
  (if d=z then 1 else 0) + (if e=z then 1 else 0 : ℕ)

def row (a b c d e : K) : V :=
  ⟨tally 0 a b c d e,tally 1 a b c d e,tally 2 a b c d e,tally 3 a b c d e,tally 4 a b c d e⟩

def cycle (a b c d e : K) := allowed a b c ∧ allowed b c d ∧ allowed c d e ∧
  allowed d e a ∧ allowed e a b
instance (a b c d e : K) : Decidable (cycle a b c d e) := by unfold cycle;infer_instance

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 512 in
theorem rows_checked : ∀ a b c d e : K,
    cycle a b c d e → cycle a c e b d →
    opts.any (fun r => decide (r = row a b c d e)) = true := by
  intro a
  have cases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by revert a;decide +kernel
  rcases cases with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem choices (a b c d e : K) (u : cycle a b c d e) (v : cycle a c e b d) :
    row a b c d e ∈ opts := by
  obtain ⟨r,hr,h⟩ := List.any_eq_true.mp (rows_checked a b c d e u v)
  exact of_decide_eq_true h ▸ hr

def vector (f : K → K) := row (f 0) (f 1) (f 2) (f 3) (f 4)

theorem triple (h : Clean f) (i j k : K) (e : i+k=2*j) (ne : i ≠ k) :
    allowed (f i) (f j) (f k) := by
  have g := h.triple i j k e ne
  unfold allowed at g ⊢
  rcases g with p|p
  · exact Or.inl (sub_left_inj.mp p)
  right
  intro u
  apply p
  linear_combination u

theorem in_list (h : Clean f) : vector f ∈ opts :=
  choices _ _ _ _ _ ⟨triple h 0 1 2 (by decide) (by decide),triple h 1 2 3 (by decide) (by decide),
    triple h 2 3 4 (by decide) (by decide),triple h 3 4 0 (by decide) (by decide),
    triple h 4 0 1 (by decide) (by decide)⟩
    ⟨triple h 0 2 4 (by decide) (by decide),triple h 2 4 1 (by decide) (by decide),
    triple h 4 1 3 (by decide) (by decide),triple h 1 3 0 (by decide) (by decide),
    triple h 3 0 2 (by decide) (by decide)⟩

theorem vector_get (f : K → K) (z : K) :
    (vector f).get z = (fiber f z).card := by
  have e : (fiber f z).card = tally z (f 0) (f 1) (f 2) (f 3) (f 4) := by
    have un : (univ : Finset K) = {0,1,2,3,4} := by decide +kernel
    rw [fiber,card_filter,un,sum_insert (by decide),sum_insert (by decide),
      sum_insert (by decide),sum_insert (by decide),sum_singleton]
    simp only [tally,add_assoc]
  rw [e]
  have cases : z=0 ∨ z=1 ∨ z=2 ∨ z=3 ∨ z=4 := by clear e;revert z;decide +kernel
  rcases cases with rfl|rfl|rfl|rfl|rfl <;> rfl

#print axioms in_list
end Torus.Five.Profile.Test
