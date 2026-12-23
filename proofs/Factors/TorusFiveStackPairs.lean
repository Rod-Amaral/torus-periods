import TorusFiveStackMass
namespace Torus.Strips
open Finset
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {u : ZMod q} {z : ZMod p} {V : Finset I}


theorem Family.collisions_bound (a : Family f V u z) (h : Grid q p f) :
    (collisions q f V).card≤2*(sparse p f V).card := by
  let W := collisions q f V
  have prop (i : W) := (collision_spec q).mp i.property
  choose L g j using fun i : W => a.meet h (prop i).1 (prop i).2.1
    (prop i).2.2.1 (prop i).2.2.2
  have sm (i) := a.exclusive h (g i) (j i) (prop i).2.2.1 (prop i).2.2.2
  have sub (i : W) : L i∈sparse p f V :=
    mem_filter.mpr ⟨mem_univ _,(card_le_card (sm i)).trans card_le_two⟩
  let E := Fintype.equivFin I
  let code (i : W) : Bool × ↥(sparse p f V) :=
    (decide (E i.val.1 < E i.val.2),⟨L i,sub i⟩)
  have inj : Function.Injective code := by
    intro i k eq
    have e : L i=L k := congrArg (fun w => w.2.val) eq
    have ord : decide (E i.val.1 < E i.val.2)=decide (E k.val.1 < E k.val.2) :=
      congrArg Prod.fst eq
    have x := sm k (show i.val.1 ∈ stripe f V (L k) from e ▸ g i)
    have y := sm k (show i.val.2 ∈ stripe f V (L k) from e ▸ j i)
    simp only [mem_insert,mem_singleton] at x y
    have nne := (prop i).2.2.2
    have ne := E.injective.ne (prop k).2.2.2
    rcases x with x|x <;> rcases y with y|y
    · exact (nne (x.trans y.symm)).elim
    · exact Subtype.ext (Prod.ext x y)
    · rw [x,y] at ord
      rcases lt_or_gt_of_ne ne with lt|lt
      · simp [lt,lt.asymm] at ord
      · simp [lt,lt.asymm] at ord
    exact (nne (x.trans y.symm)).elim
  have b := Fintype.card_le_of_injective code inj
  simpa only [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe] using b

theorem Family.square_bound (a : Family f V u z) (h : Grid q p f) :
    V.card^2 ≤ q*q*(2*(sparse p f V).card+V.card) :=
  (collision_est q f V).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (a.collisions_bound h) _))

#print axioms Family.square_bound
end Torus.Strips
