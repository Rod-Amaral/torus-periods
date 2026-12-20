import TorusFiveShare

/-! Three whole rows with a given third digit allow at most one exterior
    slope at that digit. They cannot see both a zero and a nonzero slope. -/
namespace Torus.Five.Profile.Cluster
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {a : ℤ} {G H L : Cluster T 2 a} {i j k s t : K} {f g : K → K}

theorem fixed.angle (p : G.fixed f) (ht : Valid T) (inj : Set.InjOn f ↑G.rows)
    (hi : i ∈ G.rows) (hj : j ∈ G.rows) (hk : k ∈ G.rows)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : sec f i j ≠ sec f i k := by
  intro e
  apply jk
  apply p.clean ht hi hj hk (fun r => ij (inj hi hj r.symm)) (fun r => ik (inj hi hk r.symm))
  exact (div_eq_div_iff (sub_ne_zero.mpr ij.symm) (sub_ne_zero.mpr ik.symm)).mp e

theorem fixed.unique_slope (p : G.fixed f) (ht : Valid T) (size : 3 ≤ G.rows.card)
    (ph : Join G H s) (pl : Join G L t)
    (hh : H.rows.Nonempty) (hl : L.rows.Nonempty) : s=t := by
  have sn : s ≠ 0 := ph.ok.resolve_right (by decide)
  have tn : t ≠ 0 := pl.ok.resolve_right (by decide)
  have inj := p.inj ht (p.from_join ht ph sn hh)
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := Slice.get_three _ size
  have ab := p.angle ht inj hi hj hk ij ik jk
  have ac := p.angle ht inj hj hi hk ij.symm jk ik
  rw [sec_equal f j i] at ac
  have bc := p.angle ht inj hk hi hj ik.symm jk.symm ij
  rw [sec_equal f k i,sec_equal f k j] at bc
  by_contra! st
  let S : Finset K := {s,t,0}
  have outside {u w : K} (uw : u ≠ w) (hu : u ∈ G.rows) (hw : w ∈ G.rows) :
      sec f u w ∉ S := by
    have nz : sec f u w ≠ 0 := div_ne_zero
      (sub_ne_zero.mpr (fun e => uw (inj hu hw e.symm))) (sub_ne_zero.mpr uw.symm)
    simp only [S,mem_insert,mem_singleton]
    rintro (e|e|e)
    · exact p.avoids ht ph hh hu hw uw ((div_eq_iff (sub_ne_zero.mpr uw.symm)).mp e)
    · exact p.avoids ht pl hl hu hw uw ((div_eq_iff (sub_ne_zero.mpr uw.symm)).mp e)
    exact nz e
  have mass : S.card=3 := by
    unfold S
    rw [card_insert_of_notMem (by simp [st,sn]),card_pair tn]
  have ub := card_le_card (subset_univ (insert (sec f i j)
    (insert (sec f i k) (insert (sec f j k) S))))
  rw [card_insert_of_notMem (by simp [ab,ac,outside ij hi hj]),
    card_insert_of_notMem (by simp [bc,outside ik hi hk]),
    card_insert_of_notMem (outside jk hj hk),mass,card_univ,ZMod.card] at ub
  omega

theorem fixed.mixed (p : G.fixed f) (q : H.fixed g) (ht : Valid T)
    (diff : H.x ≠ G.x) (eq : H.b=G.b) (ph : Join G L s)
    (occ : G.rows.Nonempty) (hh : H.rows.Nonempty) (hl : L.rows.Nonempty) : False := by
  obtain ⟨i,hi⟩ := occ
  obtain ⟨j,hj⟩ := hh
  exact p.share q ht diff eq hi hj (p.from_join ht ph (ph.ok.resolve_right (by decide)) hl i hi)

#print axioms fixed.unique_slope
#print axioms fixed.mixed
end Torus.Five.Profile.Cluster
