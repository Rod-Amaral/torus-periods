import TorusFiveTripleBound

/-! Twenty points distributed over five slopes cannot all lie in groups of four. -/
namespace Torus.Five.Profile
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data}

theorem force_constant (f : K → K → K)
    (test : ∀ s z : K, Rules (fun i => (fiber (f i) (s*i+z)).card))
    (i a : K) (heavy : 3 ≤ (fiber (f i) a).card) :
    ∃ j b, ∀ k, f j k = b := by
  by_contra! no
  have cap (j b : K) : (fiber (f j) b).card ≤ 4 := by
    obtain ⟨k,ne⟩ := no j b
    have sub : fiber (f j) b ⊆ rest k := by
      intro x hx
      rw [mem_rest]
      rintro rfl
      exact ne (mem_filter.mp hx).2
    exact (card_le_card sub).trans (by rw [rest,card_erase_of_mem (mem_univ _),card_univ,ZMod.card])
  let m := fun (s j : K) => (fiber (f j) (a+s*(j-i))).card
  have sum (j : K) (hj : j ∈ rest i) : ∑ s : K, m s j = 5 :=
    mass (f j) a _ (sub_ne_zero.mpr (mem_rest.mp hj))
  have ok (s : K) : Rules (m s) := by
    have e : (fun j => (fiber (f j) (s*j+(a-s*i))).card) = m s := by
      funext j
      dsimp only [m]
      rw [show s*j+(a-s*i)=a+s*(j-i) by ring]
    rw [← e]
    exact test s _
  have bound (s : K) := triple_bound (ok s) (i:=i) (by simpa [m] using heavy)
    (fun j _ => cap j _)
  have total : ∑ s : K, ∑ j ∈ rest i, m s j = ∑ _s : K, (4:ℕ) := by
    rw [sum_comm,sum_congr rfl sum,sum_const,sum_const,rest,card_erase_of_mem (mem_univ _),
      card_univ,ZMod.card]
    decide
  have full := (sum_eq_sum_iff_of_le (fun s _ => (bound s).1)).mp total
  have j : i+1 ∈ rest i := by simp [mem_rest]
  have div : 4 ∣ ∑ s : K, m s (i+1) :=
    dvd_sum fun s hs => (bound s).2 (full s hs) _ j
  rw [sum _ j] at div
  exact (by decide : ¬ 4 ∣ (5:ℕ)) div

theorem Band.constant (G : Band T 2) (ht : Valid T) : ∃ j b, ∀ k, G.val j k = b := by
  obtain ⟨i,a,h⟩ := G.repeated ht
  exact force_constant G.val (fun s z => G.counts ht s z (Or.inr rfl)) i a h

#print axioms Band.constant
end Torus.Five.Profile
