import TorusFiveStripDistance
namespace Torus.Strips
variable {q p : ℕ}

theorem gap_outer (large : 21≤q) (d : 2*q≤p+11) (near : p<2*q) : Gap q p := by
  have one : 1≤q := by omega
  have two : 2≤q := by omega
  unfold Gap
  zify [one,two] at large d near ⊢
  have b : 0 ≤ (q:ℤ)^2-15*q+35 := by nlinarith
  have w : 0 ≤ (p:ℤ)-2*q+11 := by omega
  have b' : 0 ≤ (q:ℤ)^2-9*q+2-3*((p:ℤ)-q+(q-11)) := by nlinarith
  have y : 0≤((q:ℤ)-21)^3 := pow_nonneg (by omega) _
  nlinarith [mul_nonneg w b',sq_nonneg ((q:ℤ)-21)]

theorem Grid.inconsistent {I : Type} [Fintype I] {f : I→Point} [Fact q.Prime] [Fact p.Prime]
    (h : Grid q p f) (large : 21≤q) (d : q+4≤p) (near : p<2*q) : False := by
  have dist := h.distance (by omega) d near
  have odd := (Tree.prime p).eq_two_or_odd
  exact h.small (by omega) near (gap_outer large (by omega) near)

#print axioms gap_outer
#print axioms Grid.inconsistent
end Torus.Strips
