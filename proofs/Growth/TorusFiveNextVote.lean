import TorusFiveNextPair
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d D t x y b:ℕ} {r i l:ZMod p} {A N:ℕ} {Z:ℕ→ℤ}


theorem Feasible.match_large (h:Feasible p (a+2) n z)
    (live:¬Quiet p (a+1) (child z i)) (hd:0<d)
    (bi:Prefix p (a+1) d (child z i)) {C:ℤ} {S:Finset F}
    (big:p<2*S.card) (bl:∀j∈S,∀y<p^a,z (put l (put j y))≡C [ZMOD (p:ℤ)^(d+1)])
    (li:l≠i) (eq:z (put i 0)≡C [ZMOD (p:ℤ)^d]) :
    z (put i 0)≡C [ZMOD (p:ℤ)^(d+1)] := by
  obtain ⟨k,ek⟩:=Int.modEq_iff_dvd.mp eq
  by_contra v
  have nz:(k:F)≠0:=by
    intro w
    have g:(p:ℤ)∣k:= (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp w
    exact v (Int.modEq_iff_dvd.mpr (by rw [ek,pow_succ];exact mul_dvd_mul_left _ g))
  let r:=(k:F)/(l-i)
  have nr:r≠0:=div_ne_zero nz (sub_ne_zero.mpr li)
  have bound:=h.live_half live hd bi nr
  have m (j:F) (hj:j∈S) (y:ℕ) (hy:y∈range (p^a)) :
      matchAt p d 0 r ((put l (put j y):ℤ)-put i 0) (z (put l (put j y))-z (put i 0)) := by
    rw [matchAt,show 0+1+d=d+1 by omega]
    apply ((bl j hj y (mem_range.mp hy)).sub
      (Int.ModEq.refl (z (put i 0)))).trans
    rw [ek,mul_assoc,pow_succ]
    apply Int.ModEq.mul_left'
    rw [← ZMod.intCast_eq_intCast_iff]
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,ZMod.natCast_zmod_val]
    exact (div_mul_cancel₀ _ (sub_ne_zero.mpr li)).symm
  have b:S.card*p^a≤cross (a+1) d r z i 0 := by
    rw [cross]
    apply le_trans _ (single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ l))
    rw [sum_digits p a]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _=>Nat.zero_le _))
    rw [sum_congr rfl (g:=fun _=>p^a) (by
      intro j hj
      rw [sum_congr rfl (g:=fun _=>1) (fun y hy=>ite_eq_left ⟨li,m j hj y hy⟩)]
      simp)]
    simp
  have v:=(Nat.mul_le_mul_left 2 b).trans bound
  rw [←mul_assoc,pow_succ'] at v
  exact big.not_ge (Nat.le_of_mul_le_mul_right v (Nat.pow_pos (prime p).pos))

#print axioms Feasible.match_large
end Torus.Pencil
