import TorusFiveResetAll

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p k l : ℕ} [Fact p.Prime] {B : Board a p} {z : ZMod p}
    {F G : ZMod p → Idx a p} {b c : ℤ}

theorem Board.stages (B : Board a p) (large : 19≤p) (z : ZMod p) (hi : k≤a) : Stage B z k := by
  induction k with
  | zero =>
    intro m pos le
    omega
  | succ k ih =>
    have prev := ih (by omega)
    intro m pos le u beam D s rep i y
    rcases lt_or_eq_of_le le with lt|rfl
    · exact prev m pos (by omega) u beam D s rep i y
    exact prev.all_dense large hi beam s rep y

theorem Board.uniform_cross (B : Board a p) (pos : 0<a) (big : 19≤p)
    (z r : ZMod p) : (B.cross z r).card≤1 := by
  have odd : 2<p := by omega
  by_cases ne : (B.cross z r).Nonempty
  · obtain ⟨i,hi⟩ := ne
    obtain ⟨F,f,_⟩ := B.column odd i
    rw [(B.in_cross.mp hi).2] at f
    have stage := B.stages big z (k:=a) le_rfl
    exact f.isolated odd pos (r:=r) fun k lo hi => stage.solo odd f lo hi r (mem_univ _)
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
  exact Nat.zero_le _

theorem Board.uniform_obstruction (B : Board a p) (pos : 0<a) (big : 19≤p) : 2*W a≤p := by
  have inj : Set.InjOn B.Y (B.slice 0 0) := by
    intro i hi j hj eq
    have xi := B.mem.mp hi
    have xj := B.mem.mp hj
    simp only [Board.proj,zero_mul,sub_zero] at xi xj
    exact card_le_one.mp (B.uniform_cross pos big (B.Y j) 0) i (B.in_cross.mpr ⟨xi,eq⟩)
      j (B.in_cross.mpr ⟨xj,rfl⟩)
  have bound := card_le_univ ((B.slice 0 0).image B.Y)
  rw [card_image_of_injOn inj,B.sectionSize (by omega),ZMod.card] at bound
  exact bound

#print axioms Board.uniform_obstruction
end Torus.Paired
