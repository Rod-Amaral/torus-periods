import TorusFiveUniqueSlope

/-! A third digit shared by two blocks comes with a bound on the number of rows. -/
namespace Torus.Five.Profile.Cluster
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {a : ℤ} {G H : Cluster T 2 a} {i j : K} {f g : K → K}

def prefix4 (G : Cluster T 2 a) (c : K) := a+25*rep G.b+125*rep c

theorem fixed.row_subset (p : G.fixed f) (ht : Valid T) (q : H.fixed g)
    (diff : H.x ≠ G.x) (eq : H.b=G.b) (other : H.rows.Nonempty) (hi : i ∈ G.rows) :
    G.rows ⊆ constantRows T G.x (G.prefix4 (f i)) := by
  intro j hj
  apply mem_filter.mpr
  refine ⟨mem_univ _,fun k => ?_⟩
  have e := p.shared_equal q ht diff eq other hi hj
  rw [G.code j hj,p.eq hj,e,prefix4]
  exact Int.modEq_iff_dvd.mpr ⟨-G.next f j k,by ring⟩

theorem fixed.no_share (p : G.fixed f) (q : H.fixed g) (ht : Valid T)
    (diff : H.x ≠ G.x) (eq : H.b=G.b) (big : 3 ≤ G.rows.card) (two : 2 ≤ H.rows.card) : False := by
  have hg : G.rows.Nonempty := card_pos.mp (by omega)
  have hh : H.rows.Nonempty := card_pos.mp (by omega)
  obtain ⟨i,hi⟩ := hg
  obtain ⟨j,hj⟩ := hh
  have one := big.trans (card_le_card (p.row_subset ht q diff eq ⟨j,hj⟩ hi))
  have more := two.trans (card_le_card (q.row_subset ht p diff.symm eq.symm ⟨i,hi⟩ hj))
  have low : H.prefix4 (g j) ≡ G.prefix4 (f i) [ZMOD 125] := by
    unfold prefix4
    rw [eq]
    exact Int.modEq_iff_dvd.mpr ⟨rep (f i)-rep (g j),by ring⟩
  have := three_two125 ht diff low one
  omega

#print axioms fixed.no_share
end Torus.Five.Profile.Cluster
