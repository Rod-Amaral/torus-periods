import TorusFiveGainAway
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d:ℕ} {r i j k l:ZMod p} {c:ℤ}

theorem NoGain.anchor (ha:0<a) (D : NoGain p (a+1) (child z i))
    (h : Feasible p (a+3) (n+4) z) (odd:2<p)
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

theorem NoGain.empty (ha:0<a) (D : NoGain p (a+1) (child z i))
    (h : Feasible p (a+3) (n+4) z)
    (kj:k≠j) (same : root p (child z i) k=root p (child z i) j) :
    longLoad p (a+3) 2 z (put i (put j 0))=0 := by
  unfold longLoad
  rw [sum_digits]
  apply sum_eq_zero
  intro l _
  rw [sum_digits]
  apply sum_eq_zero
  intro t _
  apply sum_eq_zero
  intro y hy
  have b := mem_range.mp hy
  unfold longWeight
  apply sum_eq_zero
  intro d hd
  apply ite_eq_right
  rintro ⟨ex,dv⟩
  have e := Int.modEq_iff_dvd.mpr dv
  by_cases li:l=i
  · subst l
    rw [dx] at ex
    have d1 : d=1 := by
      have lt := mem_range.mp hd
      by_contra v
      have eq : d=0 := by omega
      apply ex.2
      rw [eq,show 0+1=1 by decide,pow_one]
      exact dvd_mul_right _ _
    subst d
    have tj : t≠j := by
      intro a
      subst t
      apply ex.2
      rw [dx,sq,←mul_assoc]
      exact dvd_mul_right _ _
    exact D.within ha h tj b e
  apply D.away ha h kj same li (put_lt t b)
  exact e.of_dvd (pow_dvd_pow _ (by omega))

theorem DistinctRows.gain (ha:0<a) (D : DistinctRows p (a+1) (child z i))
    (h : Feasible p (a+3) n z) (odd:2<p) :
    ∃ j:F, CanCut p a 3 (child (child z i) j) := by
  by_contra! no
  have B : NoGain p (a+1) (child z i) := ⟨D,no⟩
  have g := h.raise_height (Nat.le_add_right n 4)
  obtain ⟨u,v,ne,e⟩ := (g.restrict i).duplicate odd
  have anch := B.anchor ha g odd ne e
  have b := g.all_cuts odd anch (b:=2) (by decide) (by omega)
  rw [B.empty ha g ne e] at b
  exact (Nat.pow_pos (prime p).pos).not_ge b

#print axioms DistinctRows.gain
end Torus.Pencil
