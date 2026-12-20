import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Find
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
The parameters of a line are integer multiples of one direction, measured
from A. A nonprimitive direction is harmless, since it can be divided by
the gcd and both parameters scaled up. Zero directions include repetitions.
-/
namespace Torus

def cost (p a : ℕ) := if p = 2 then 2*a-2 else 3*a-2

abbrev Point := ℤ × ℤ

def Line (m n : ℕ) (A B C : Point) : Prop :=
  ∃ i j u v : ℤ, B.1 - A.1 ≡ i*u [ZMOD m] ∧ B.2 - A.2 ≡ i*v [ZMOD n] ∧
    C.1 - A.1 ≡ j*u [ZMOD m] ∧ C.2 - A.2 ≡ j*v [ZMOD n]

def Cap {ι : Type} (m n : ℕ) (f : ι → Point) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ¬Line m n (f i) (f j) (f k)

def HasCap (m n t : ℕ) : Prop := ∃ f : Fin t → Point, Cap m n f

open Classical in
noncomputable def tau (m n : ℕ) : ℕ := Nat.findGreatest (HasCap m n) (2*m)

theorem tau_spec {m n : ℕ} (_hm : 0 < m) (_hn : 0 < n) : HasCap m n (tau m n) := by
  classical
  exact Nat.findGreatest_spec (P := HasCap m n) (Nat.zero_le (2*m))
    ⟨fun _ => (0,0), fun i => i.elim0⟩

theorem tau_bound (m n : ℕ) : tau m n ≤ 2*m := by
  classical
  exact Nat.findGreatest_le (P := HasCap m n) _

theorem row_bound {m n k : ℕ} (hm : 0 < m) (h : HasCap m n k) : k ≤ 2*m := by
  classical
  obtain ⟨f, hf⟩ := h
  let row : Fin k → Fin m := fun i =>
    ⟨((f i).1 % m).toNat, by
      have hh := Int.emod_lt_of_pos (f i).1 (show (0:ℤ) < m by omega)
      omega⟩
  let earlier (i : Fin k) := ∃ j, j < i ∧ row j = row i
  let code (i : Fin k) : Bool × Fin m := (decide (earlier i), row i)
  have no : ∀ i j, i < j → code i ≠ code j := by
    intro i j ij e
    have r : row i = row j := congrArg Prod.snd e
    have ej : earlier j := ⟨i, ij, r⟩
    have ei : earlier i := of_decide_eq_true ((congrArg Prod.fst e).trans (decide_eq_true ej))
    obtain ⟨l, li, rl⟩ := ei
    have eq {a b} (hr : row a = row b) : (f a).1 ≡ (f b).1 [ZMOD m] := by
      have := congrArg Fin.val hr
      have ha := Int.emod_nonneg (f a).1 (show (m:ℤ) ≠ 0 by omega)
      have hb := Int.emod_nonneg (f b).1 (show (m:ℤ) ≠ 0 by omega)
      simp only [row] at this
      unfold Int.ModEq
      omega
    apply hf l i j li.ne (li.trans ij).ne ij.ne
    refine ⟨(f i).2 - (f l).2, (f j).2 - (f l).2, 0, 1, ?_, ?_, ?_, ?_⟩
    · simpa using (eq rl.symm).sub (Int.ModEq.refl (n := (m:ℤ)) (f l).1)
    · simp
    · simpa using (eq (rl.trans r).symm).sub (Int.ModEq.refl (n := (m:ℤ)) (f l).1)
    · simp
  have inj : Function.Injective code := by
    intro i j e
    exact le_antisymm (le_of_not_gt fun h => no j i h e.symm) (le_of_not_gt fun h => no i j h e)
  simpa using Fintype.card_le_of_injective code inj

theorem le_tau {m n k : ℕ} (hm : 0 < m) (h : HasCap m n k) : k ≤ tau m n := by
  classical
  exact Nat.le_findGreatest (P := HasCap m n) (row_bound hm h) h

end Torus
