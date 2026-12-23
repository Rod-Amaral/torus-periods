import TorusFivePairedBeamExists

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p k l : ℕ} [Fact p.Prime] {B : Board a p} {z : ZMod p}
    {F G : ZMod p → Idx a p} {b c : ℤ}

theorem Board.cross_small (B : Board a p) (h : Range a p) (z r : ZMod p) :
    (B.cross z r).card≤1 := by
  obtain ⟨t,level⟩ := B.levels h z
  apply (B.cross_le h.odd z r t).trans
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨xi,yi⟩ := B.in_cross.mp hi
  obtain ⟨xj,yj⟩ := B.in_cross.mp hj
  by_contra n
  have neq : ¬Agree (a+1) (B.x i) (B.x j) := by
    intro e
    apply B.separate h.odd n (xi.trans xj.symm) (yi.trans yj.symm) 0
    rw [B.col_eq,zero_mul,zero_mul,sub_zero,sub_zero]
    exact e
  obtain ⟨m,hm,dx,nx⟩ := first_diff neq
  have dy := B.lip h.odd (xi.trans xj.symm) (yi.trans yj.symm) (by omega) dx
  obtain ⟨k,u,beam,eq⟩ := beam_exists h.pos hm (Int.modEq_iff_dvd.mp dx)
    (mt Int.modEq_iff_dvd.mpr nx) (Int.modEq_iff_dvd.mp dy)
  have hi := beam.2.1
  exact n ((level k beam.1 (by omega)).separate h beam xi yi xj yj ((stripe_iff _ _ _).mpr eq))

theorem Board.obstruction (B : Board a p) (h : Range a p) : 2*W a≤p := by
  have inj : Set.InjOn B.Y (B.slice 0 0) := by
    intro i hi j hj eq
    have xi := B.mem.mp hi
    have xj := B.mem.mp hj
    simp only [Board.proj,zero_mul,sub_zero] at xi xj
    exact card_le_one.mp (B.cross_small h (B.Y j) 0) i (B.in_cross.mpr ⟨xi,eq⟩)
      j (B.in_cross.mpr ⟨xj,rfl⟩)
  have bound := card_le_univ ((B.slice 0 0).image B.Y)
  rw [card_image_of_injOn inj,B.sectionSize h.odd,ZMod.card] at bound
  exact bound

#print axioms Board.obstruction
end Torus.Paired
