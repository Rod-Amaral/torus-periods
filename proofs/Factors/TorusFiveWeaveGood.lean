import TorusFiveWeaveAway
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {i j k l : ZMod p}

theorem DistinctRows.anchor (ha:0<a) (D : DistinctRows p (a+1) (child z i))
    (h : Feasible p (a+3) (heightIndex p (a+1)+4) z) (odd:2<p)
    (kj:k≠j) (same : root p (child z i) k=root p (child z i) j) :
    put i (put j 0)∈anchors p (a+2) z := by
  have g := h.restrict i
  have act := D.active (by omega) g odd
  have flat : ¬Active (root p z) :=
    fun e => D.nonquiet (by omega) g odd (no_second h.lip h.free e i)
  have none : outside (root p z) i=∅ :=
    eq_empty_iff_forall_notMem.mpr fun l hl => flat ⟨l,i,(mem_filter.mp hl).2⟩
  let f := root p (child z i)
  have le : (outside f j).card≤p-2 := by
    have cnt : (Square.part f j).card+(outside f j).card=p := by
      unfold Square.part outside
      simpa [ZMod.card] using (card_filter_add_card_filter_not (s:=univ) (fun l => f l=f j))
    have two : 1<(Square.part f j).card := one_lt_card.mpr
      ⟨k,Square.mem_part.mpr same,j,Square.mem_part.mpr rfl,kj⟩
    omega
  have pos := Nat.pow_pos (prime p).pos (n:=a+1)
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (put_lt i (put_lt j pos)),?_⟩
  rw [use_step h.lip,none,card_empty,zero_mul,zero_add,use_step g.lip,
    (no_second g.lip g.free act j).load_eq pos,mul_zero,add_zero,
    pow_succ' p (a+1),mul_left_comm (p-2)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ le)

theorem exact_zero {x y:ℕ} (e : Exact p 0 ((y:ℤ)-x)) : (y:ZMod p)≠x := by
  intro eq
  apply e.2
  rw [show 0+1=1 by decide,pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
  simpa using eq.symm

#print axioms DistinctRows.anchor
end Torus.Pencil
