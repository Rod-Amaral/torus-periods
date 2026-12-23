import TorusFiveAxleConflict
import TorusFiveAxleDelay
import TorusFiveAxleLift
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {a b d n t s x y k j m r:ℕ} {z u:ℕ→ℤ} {f:ℕ→ZMod 2} {i l A B:ZMod 2}
local notation "bit" => (1:ZMod 2)

theorem Lock.down (g:Lock (a+1) n z u) (i:ZMod 2) :
    Lock a n (child z i) (u ∘ put i) := by
  have b := g.stop
  have eq (x:ℕ) (hx:x<2^(a+2)) (y:ℕ) (hy:y<2^(a+2)) :
      (4:ℤ) ∣ u (put i y)-u (put i x) := by
    apply g.stable _ (put_lt i hx) _ (put_lt i hy)
    · rw [dx];exact dvd_mul_right _ _
    exact b _ (put_lt i hx) _ (put_lt i hy)
  refine ⟨g.ok.subtree i,b.down g.ok.lip i,g.mid.delay g.ok.lip b i,
    fun x hx => g.odd _ (put_lt i hx),g.ban.down g.ok.lip i,fun x hx y hy _ _ => eq x hx y hy,?_⟩
  intro x hx y hy _
  have s := g.sync _ (put_lt i hx) _ (put_lt i hy) (by rw [dx];exact dvd_mul_right _ _)
  have f := g.mid.fee g.ok b hx hy i
  exact iff_of_true (SameCost.down g.ok.lip (s.mpr (eq x hx y hy)) f) (eq x hx y hy)

theorem Lock.impossible (g:Lock a n z u) : False := by
  induction a generalizing z u with
  | zero =>
    have h := g.mid _ (put_lt (0:ZMod 2) (by decide:0<2^1))
    rw [load_step g.ok.lip,before_zero (t:=1) g.stop (by decide:0<2^1) le_rfl] at h
    omega
  | succ a ih => exact ih (g.down 0)

#print axioms Lock.down
#print axioms Lock.impossible
end Torus.Pencil
