import TorusFiveBinary

/-! A pair of rows exhausting one projection forces the opposite
    block to have at most one row at the prescribed level. -/
namespace Torus.Five.Profile.Cluster
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {d : ℕ} {a : ℤ} {G H : Cluster T d a}
variable {i j s z : K}

theorem Join.tight (p : Join G H s) (ht : Valid T)
    (hi : i ∈ G.rows) (hj : j ∈ G.rows) (ij : i ≠ j)
    (u : 0 < (fiber (G.val i) (s*i+z)).card)
    (w : 0 < (fiber (G.val j) (s*j+z)).card)
    (sum : 5 ≤ (fiber (G.val i) (s*i+z)).card + (fiber (G.val j) (s*j+z)).card) :
    H.rows.card ≤ 1 := by
  by_contra! h
  obtain ⟨v,hv,r,hr,ne⟩ := one_lt_card.mp h
  let t := H.val v 0-s*v
  have th : t ∈ H.buckets s := mem hv s 0
  have bound := p.pair_bound ht hi hj ij ⟨t,th⟩ u w
  have one : (H.buckets s).card ≤ 1 := by omega
  have eq : H.fixed (fun x => s*x+t) := by
    intro x hx k
    exact sub_eq_iff_eq_add'.mp (card_le_one.mp one _ (mem hx s k) _ th)
  exact eq.avoids ht p.swap ⟨i,hi⟩ hv hr ne (by ring)

theorem Join.two_sizes (p : Join G H s) (ht : Valid T)
    (sn : s ≠ 0) (full : ∀ i, i ∈ G.rows) {h l : K} (ne : l ≠ h)
    {m : ℕ} (a : 0 < m) (b : m < 5)
    (more : ∀ u, (fiber (G.val u) h).card = m)
    (less : ∀ u, (fiber (G.val u) l).card = 5-m) :
    H.rows.card ≤ 1 := by
  let v := (l-h)/s
  have vn : v ≠ 0 := div_ne_zero (sub_ne_zero.mpr ne) sn
  have left : (fiber (G.val 0) (s*0+h)).card=m := by simpa using more 0
  have right : (fiber (G.val v) (s*v+h)).card=5-m := by
    rw [show s*v+h=l by unfold v;rw [mul_div_cancel₀ _ sn,sub_add_cancel]]
    exact less v
  apply p.tight (z:=h) ht (full 0) (full v) vn.symm <;> omega

#print axioms Join.tight
#print axioms Join.two_sizes
end Torus.Five.Profile.Cluster
