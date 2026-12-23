import TorusFiveRegionChain

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p k l : ℕ} [Fact p.Prime] {B : Board a p} {z : ZMod p}
    {F G : ZMod p → Idx a p} {b c : ℤ}

theorem Board.wide_cross (B : Board a p) (pos : 0<a) (big : 20*a+12<p)
    (z r : ZMod p) : (B.cross z r).card≤1 := by
  have odd : 2<p := by omega
  by_cases ne : (B.cross z r).Nonempty
  · obtain ⟨i,hi⟩ := ne
    obtain ⟨F,f,_⟩ := B.column odd i
    rw [(B.in_cross.mp hi).2] at f
    obtain ⟨l,d⟩ := f.maximal
    obtain ⟨_,R,size,_,_,all⟩ := d.chain odd big (k:=a) le_rfl
    have le := d.le
    obtain ⟨t,ht⟩ := card_pos.mp (by omega : 0<R.card)
    exact (B.cross_le odd z r t).trans
      (f.isolated odd pos (r:=t) (fun k lo hi => all k lo hi t ht))
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
  exact Nat.zero_le _

theorem Board.wide_obstruction (B : Board a p) (pos : 0<a) (big : 20*a+12<p) : 2*W a≤p := by
  have inj : Set.InjOn B.Y (B.slice 0 0) := by
    intro i hi j hj eq
    have xi := B.mem.mp hi
    have xj := B.mem.mp hj
    simp only [Board.proj,zero_mul,sub_zero] at xi xj
    exact card_le_one.mp (B.wide_cross pos big (B.Y j) 0) i (B.in_cross.mpr ⟨xi,eq⟩)
      j (B.in_cross.mpr ⟨xj,rfl⟩)
  have bound := card_le_univ ((B.slice 0 0).image B.Y)
  rw [card_image_of_injOn inj,B.sectionSize (by omega),ZMod.card] at bound
  exact bound

#print axioms Board.wide_obstruction
end Torus.Paired
