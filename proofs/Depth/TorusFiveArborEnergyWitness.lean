import TorusFiveArborJumpEvent
import TorusFiveArborLevelClear
import TorusFiveArborEnergyBetween
namespace Torus.Chain.Canopy.Energy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.PrimeBudget
open scoped Classical
open Torus.Compression.Pivot.Majority.Rays.Fan
variable {ι : Type} {p a d b k j m n h t : ℕ} {u v : ι}
variable {f : ι → Point}
variable {S U : Finset ℕ} {x y r g c : ℕ} {z : ℕ → ℤ}
variable [Fact p.Prime] {s : ZMod p}
open Torus.Pencil.Arbor.Depth.Orders
open Torus.Pencil.Arbor.Depth Torus.Chain.Divide Jump

theorem price_odd (O : 2<p) (H : Feasible p (a+1) n z) : 2*(a+1) ≤ n := by
  by_cases Z : a=0
  · have := H.high_odd O
    omega
  exact (Peaks.base p O a).trans (H.index_le (by omega))

theorem first_full (O : 2<p) (H : Feasible p (a+1) n z) :
    ∃ g, g + 2*(a+1) ≤ n ∧ Deep p 0 (a+1) g z ∧ ¬ Deep p 0 (a+1) (g+1) z ∧
      ∀ r : ZMod p, r ≠ 0 → ∃ x < p^(a+1), load (a+1) g r z x = p^a := by
  induction n generalizing z with
  | zero =>
    have := H.high_odd O
    omega
  | succ n ih =>
    by_cases Q : Quiet p (a+1) z
    · have R : Dilated p (a+1) z (Torus.Tree.cut p (a+1) z) :=
        fun _ X _ Y => cut_diff H.lip Q X Y
      obtain ⟨g,G,D,N,A⟩ := ih (H.cut Q)
      refine ⟨g+1,by omega,(R.deep g).mpr D,fun T => N ((R.deep _).mp T),?_⟩
      intro r U
      obtain ⟨x,X,L⟩ := A r U
      exact ⟨x,X,(shift_load H.lip Q g r X).trans L⟩
    refine ⟨0,by simpa using price_odd O H,bottom H.lip _,fun D =>
      Q ((deep_one H.lip).mp D),?_⟩
    intro r U
    by_contra! R
    apply Q
    have B : Limited p (a+1) z := by
      intro x X s W
      rw [Nat.add_sub_cancel]
      exact load_any H.free X (mem_units.mp W)
    exact spare H.lip B U (fun x X => lt_of_le_of_ne (load_any H.free X U) (R x X))

theorem extremal (O : 2<p) (H : Feasible p (a+d+1) n z) (R : r < p^d) :
    ∃ g, d+g+2*(a+1) ≤ n ∧ DeepAt p d (a+d+1) g z r ∧
    ¬ DeepAt p d (a+d+1) (g+1) z r ∧ Filled p (a+d) g d z r ∧
      Torus.Pencil.Arbor.Depth.Clear p (a+d) g d z r := by
  induction d generalizing z r n with
  | zero =>
    obtain ⟨g,G,D,N,F⟩ := first_full O H
    refine ⟨g,by omega,(entire _ _ _ _ _).mpr D,fun T => N ((entire _ _ _ _ _).mp T),?_,?_⟩
    · intro s S
      obtain ⟨x,X,J⟩ := F s S
      have A : r < p^(a+1) := R.trans_le (Nat.pow_le_pow_right (prime p).pos (by omega))
      refine ⟨x,X,by simp,?_,J⟩
      simpa using D r A x X 0 le_rfl (by simp)
    · intro _ _ b B
      omega
  | succ d ih =>
    obtain ⟨i,u,U,rfl⟩ := breakdown R
    have := H.high_odd O
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨g,G,D,N,F,C⟩ := ih (H.restrict i) U
    refine ⟨g,by omega,(at_child H.lip i).mpr D,fun T => N ((at_child H.lip i).mp T),
      Filled.up H F, Torus.Pencil.Arbor.Depth.Clear.up H F C⟩

#print axioms extremal
end Torus.Chain.Canopy.Energy
