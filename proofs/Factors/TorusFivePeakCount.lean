import TorusFivePeakCross
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d:ℕ} {i:ZMod p}

noncomputable def agree (p a d:ℕ) (z:ℕ→ℤ) (x:ℕ) :=
  (range (p^a)).filter (fun y => z x ≡ z y [ZMOD (p:ℤ)^d])

theorem Prefix.off_count (lip:Lip p z) (all:Prefix p (a+1) d z)
    (b:Prefix p a d (child z i)) :
    p^(a+1) ≤ (agree p (a+1) (d+1) z (put i 0)).card +
      ∑ r∈units p, cross a d r z i 0 := by
  let A (x:ℕ) := z (put i 0) ≡ z x [ZMOD (p:ℤ)^(d+1)]
  have pos := Nat.pow_pos (prime p).pos (n:=a)
  have incl (l:F) (y:ℕ) (hy:y<p^a) (no:¬ A (put l y)) :
      ∃ r∈units p, l≠i ∧ matchAt p d 0 r ((put l y:ℤ)-put i 0)
        (z (put l y)-z (put i 0)) := by
    have li : l≠i := by rintro rfl;exact no (b.mod_put lip pos hy)
    obtain ⟨c,hc⟩ := all _ (put_lt i pos) _ (put_lt l hy)
    have nc : (c:F)≠0 := by
      intro e
      apply no
      unfold A
      rw [Int.modEq_iff_dvd,hc,pow_succ]
      apply mul_dvd_mul_left
      rw [←Int.modEq_zero_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_zero]
      exact e
    let r:F := (c:F)/(l-i)
    refine ⟨r,mem_units.mpr (div_ne_zero nc (sub_ne_zero.mpr li)),li,?_⟩
    rw [matchAt,hc,show 0+1+d=d+1 by omega,mul_assoc,pow_succ]
    apply Int.ModEq.mul_left'
    rw [←ZMod.intCast_eq_intCast_iff]
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,ZMod.natCast_zmod_val]
    exact (div_mul_cancel₀ _ (sub_ne_zero.mpr li)).symm
  have cmp : ((range (p^(a+1))).filter fun y => ¬ A y).card ≤
      ∑ r∈units p, cross a d r z i 0 := by
    rw [card_filter,sum_digits]
    unfold cross
    rw [sum_comm (s:=units p)]
    apply sum_le_sum
    intro l _
    rw [sum_comm (s:=units p)]
    apply sum_le_sum
    intro y hy
    split
    next no =>
      obtain ⟨r,hr,e⟩ := incl l y (mem_range.mp hy) no
      apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) hr)
      rw [ite_eq_left e]
    exact Nat.zero_le _
  have g := card_filter_add_card_filter_not (s:=range (p^(a+1))) A
  rw [card_range] at g
  exact g.ge.trans (Nat.add_le_add_left cmp _)

#print axioms Prefix.off_count
end Torus.Pencil
