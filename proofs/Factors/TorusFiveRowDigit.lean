import TorusFiveRowRange
import TorusFiveMinimum

namespace Torus.Pencil
open Finset Torus.Tree Torus.RowGraph
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p

theorem Feasible.oblique (h : Feasible p (a+1) n z) : Oblique (root p z) :=
  injective h.lip (limited h.free)

theorem Feasible.digit_range (h : Feasible p (a+1) n z) (odd : 2<p) :
    ((∃ u v w : F, u ≠ 0 ∧ ∀ x : F, root p z x = u*x^2+v*x+w) ∧
      2*(univ.image (root p z)).card=p+1) ∨ 3*(univ.image (root p z)).card ≤ p+3 :=
  h.oblique.dichotomy odd

open scoped Classical in
theorem critical_single (ho : 2 < p) (h : Critical p (a+4) z)
    (act : Active (root p z)) :
    (univ.filter fun i : F => Active (root p (nextGraph p (a+3) z i))).card ≤ 1 := by
  have g : Oblique (root p z) := injective h.lip (limited h.free)
  have size (i : F) (hi : Active (root p (nextGraph p (a+3) z i))) :
      rowSize (root p z) i=1 := by
    have e : Square.part (root p z) i={i} := by
      ext l
      rw [mem_singleton,Square.mem_part]
      exact ⟨singleton ho h act hi, fun a => by rw [a]⟩
    rw [rowSize,e,card_singleton]
  exact card_le_one.mpr (fun i hi j hj =>
    g.singleton ho (size i (mem_filter.mp hi).2) (size j (mem_filter.mp hj).2))

#print axioms Feasible.digit_range
#print axioms critical_single
end Torus.Pencil
