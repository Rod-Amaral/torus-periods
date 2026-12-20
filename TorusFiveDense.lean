import TorusFiveDensity

/-! A necessary condition for every block having no constant row. -/
namespace Torus.Five.Profile
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {x : K} {a : ℤ} {n : ℕ}

theorem Band.dense (G : Band T n) (ht : Valid T)
    (varies : ∀ i c, ∃ k, G.val i k ≠ c) :
    Density.crowded (fun i z => (fiber (G.val i) z).card) := by
  apply Density.force (G.clean ht) _ varies (G.repeated ht)
  exact fun s sn t => G.counts ht s t (Or.inl sn)

theorem dense125 (ht : Valid T) (h : same T n x a) (le : n ≤ 2)
    (varies : ∀ i c, ∃ k, (digitValue T n x a i k:K) ≠ c) :
    ∃ i j l z, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
      3 ≤ (fiber (fun k => (digitValue T n x a i k:K)) z).card ∧
      2 ≤ (fiber (fun k => (digitValue T n x a j k:K)) z).card ∧
      2 ≤ (fiber (fun k => (digitValue T n x a l k:K)) z).card :=
  (sectionOf h le).dense ht varies

#print axioms dense125
end Torus.Five.Profile
