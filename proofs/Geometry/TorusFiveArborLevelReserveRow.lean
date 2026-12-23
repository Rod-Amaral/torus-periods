import TorusFiveArborLevelReserve
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

theorem Budget.down (H:Feasible p (a+2) n z) (P:Prefix p (a+2) c z)
    (w:Budget p (a+1) b c z) (i:F):Budget p a b c (child z i):=by
  intro x hx
  have E: (∑ w ∈ range c ×ˢ units p,load (a+2) w.1 w.2 z (put i x))=
      p*(∑ w ∈ range c ×ˢ units p,load (a+1) w.1 w.2 (child z i) x):=by
    rw [mul_sum]
    apply sum_congr rfl
    rintro ⟨d,r⟩ hm
    obtain ⟨e,R⟩:=mem_product.mp hm
    have D:=noDebit (P.lower (Nat.succ_le_of_lt (mem_range.mp e))) hx (mem_units.mp R) i
    change load (a+2) d r z (put i x)=_
    rw [load_step H.lip,D,zero_add]
  have U:=w _ (put_lt i hx)
  rw [E,pow_succ',mul_left_comm 2 p,←mul_add] at U
  apply Nat.le_of_mul_le_mul_left _ (prime p).pos
  apply le_trans _ U
  rw [mul_left_comm,mul_sum]
  exact Nat.mul_le_mul_left 2 (sum_le_sum (fun w _=>gap_branch H.lip i _ _ _ _))

theorem Silent.free (A:Silent p a c z) (w:ℕ×F) (hw:w∈range c ×ˢ units p) (x:ℕ):
    gap (a+1) w.1 w.2 z x=0:=by
  apply Nat.eq_zero_of_le_zero
  apply gap_le
  intro y hy _
  rw [A y hy _ (mem_range.mp (mem_product.mp hw).1) _ (mem_units.mp (mem_product.mp hw).2)]
  exact Nat.zero_le _

theorem Budget.row (H:Feasible p (a+2) n z) (R:Budget p (a+1) b (t+1) z)
    (P:Prefix p (a+2) t z) (Q:Silent p a (t+1) (child z j)) (hx:x<p^(a+1)):
    2*(p*waste p (a+1) b (child z j) x)≤
      p^(a+1)+2*(∑r∈units p,cross (a+1) t r z j x):=by
  have E:(∑ w ∈ range (t+1) ×ˢ units p,load (a+2) w.1 w.2 z (put j x))=
      ∑r∈units p,cross (a+1) t r z j x:=by
    rw [sum_product,sum_range_succ]
    have L: (∑ d ∈ range t,∑ r ∈ units p,load (a+2) d r z (put j x))=0:=by
      apply sum_eq_zero
      intro d hd
      apply sum_eq_zero
      intro r hr
      have g:=mem_range.mp hd
      have U:=mem_units.mp hr
      rw [load_step H.lip,noDebit (P.lower (Nat.succ_le_of_lt g)) hx U,
        Q _ hx d (by omega) r U]
      simp
    have R:(∑r∈units p,load (a+2) t r z (put j x))=∑r∈units p,cross (a+1) t r z j x:=by
      apply sum_congr rfl
      intro r hr
      rw [load_step H.lip,Q _ hx t (Nat.lt_succ_self _) r (mem_units.mp hr)]
      simp
    exact (congrArg₂ Nat.add L R).trans (zero_add _)
  have V:=R _ (put_lt j hx)
  rw [E] at V
  apply le_trans _ V
  apply Nat.mul_le_mul_left
  let T:=range (t+1) ×ˢ units p
  let U:=Allowed p (b+1)
  have K:(∑ w∈U \ T,gap (a+1) w.1 w.2 (child z j) x)=waste p (a+1) b (child z j) x:=by
    apply sum_subset sdiff_subset
    intro w hw h
    exact Q.free w (Classical.byContradiction fun m=>h (mem_sdiff.mpr ⟨hw,m⟩)) x
  rw [←K,mul_sum]
  exact sum_le_sum (fun _ _=>gap_branch H.lip j _ _ _ _)

#print axioms Budget.down
#print axioms Budget.row

end Depth

end Torus.Pencil.Arbor
