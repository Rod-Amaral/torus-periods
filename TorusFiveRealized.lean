import TorusFiveZone

/-! No projected-profile hypothesis is required for the exclusion. -/
namespace Torus.Five.Profile.Form
open Torus.Pencil Balanced Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {d : ℕ} {a b t : ℤ} {s z : K} {f : K → Row}
variable (G : Form)

theorem weightBound (pr : G.Placed T d a b t f) (sn : s ≠ 0) (z i : K) :
    weight (f i) (s*i+z) ≤ (points T d a b t s z i).card := by
  have two (h : ℤ) (hh : tag h) (nh : (arm h:K) ≠ 0) (val : (G.Y i h:K) = s*i+z) :
      2 ≤ (points T d a b t s z i).card := by
    have p := (pr i h hh).2
    have left := member (p 1 (Or.inl rfl)) val
    have right := member (p (-1) (Or.inr rfl)) val
    apply one_lt_card.mpr
    refine ⟨_,left,_,right,?_⟩
    intro e
    push_cast at e
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide : (2:K) ≠ 0) sn) nh) (G.unit i)
      (by linear_combination -e)
  unfold weight
  split
  · rename_i e
    obtain ⟨h,p⟩ := pr i 0 (Or.inl rfl)
    apply card_pos.mpr
    exact ⟨_,member (p 1 (Or.inl rfl)) (by simpa [e] using h : (G.Y i 0:K) = s*i+z)⟩
  split
  · rename_i cases
    rcases cases with e|e
    · have h : tag 1 := Or.inr (Or.inr rfl)
      exact two 1 h (by decide +kernel) (by simpa [e] using (pr i 1 h).1)
    have h : tag (-1) := Or.inr (Or.inl rfl)
    exact two (-1) h (by decide +kernel)
      (by simpa [e,sub_eq_add_neg] using (pr i (-1) h).1)
  exact Nat.zero_le _

theorem fits (ht : Valid T) (small : d ≤ 3) (bn : (b:K) ≠ 0)
    (pr : G.Placed T d a b t f) : Fits f := by
  intro s sn z
  exact minor (arcs ht small bn sn a t z).rules (G.weightBound pr sn z)

theorem no_rows (ht : Valid T) (small : d ≤ 3) (bn : (b:K) ≠ 0)
    (pr : G.Placed T d a b t f) (start : f 0 = 0) : False :=
  G.excluded ht small bn pr (G.fits ht small bn pr) start

#print axioms no_rows
end Torus.Five.Profile.Form
