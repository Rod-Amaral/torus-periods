import TorusFivePinAwake
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d D t x y b:ℕ} {r i l:ZMod p} {A N:ℕ} {Z:ℕ→ℤ}


theorem Feasible.quiet_next (h:Feasible p (a+2) (n+2) z)
    (q:Quiet p (a+1) (child z i))
    (live:¬Quiet p (a+1) (Torus.Tree.cut p (a+1) (child z i)))
    (bi:Prefix p (a+1) (d+1) (child z i)) (bl:Prefix p (a+1) (d+1) (child z l))
    (li:l≠i) (eq:z (put i 0)≡z (put l 0) [ZMOD (p:ℤ)^(d+1)]) :
    z (put i 0)≡z (put l 0) [ZMOD (p:ℤ)^(d+1+1)] := by
  obtain ⟨k,ek⟩:=Int.modEq_iff_dvd.mp eq
  by_contra v
  have nz:(k:F)≠0:=by
    intro w
    have g:(p:ℤ)∣k:= (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp w
    exact v (Int.modEq_iff_dvd.mpr (by rw [ek,pow_succ];exact mul_dvd_mul_left _ g))
  let r:=(k:F)/(l-i)
  have nr:r≠0:=div_ne_zero nz (sub_ne_zero.mpr li)

  have m (y:ℕ) (hy:y∈range (p^(a+1))) :
      matchAt p (d+1) 0 r ((put l y:ℤ)-put i 0) (z (put l y)-z (put i 0)) := by
    rw [matchAt,show 0+1+(d+1)=d+1+1 by omega]
    apply ((bl.mod_put h.lip (mem_range.mp hy) (Nat.pow_pos (prime p).pos)).sub
      (Int.ModEq.refl (z (put i 0)))).trans
    rw [ek,mul_assoc,pow_succ]
    apply Int.ModEq.mul_left'
    rw [← ZMod.intCast_eq_intCast_iff]
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,ZMod.natCast_zmod_val]
    exact (div_mul_cancel₀ _ (sub_ne_zero.mpr li)).symm
  have b:p^(a+1)≤cross (a+1) (d+1) r z i 0 := by
    rw [cross]
    apply le_trans _ (single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ l))
    rw [sum_congr rfl (g:=fun _=>1) (fun y hy=>ite_eq_left ⟨li,m y hy⟩)]
    simp
  apply live
  have H:=(h.restrict i).cut q
  suffices S:∀x<p^(a+1),load (a+1) d r (Torus.Tree.cut p (a+1) (child z i)) x=0 by
    cases d with
    | zero=>exact spare H.lip (limited H.free) nr (by
        intro x hx;rw [S x hx];exact Nat.pow_pos (prime p).pos)
    | succ k=>
      apply prefix_quiet H.lip _ S
      intro x hx y hy
      have g:=bi x hx y hy
      rw [cut_diff (Lip.sub h.lip i) q hx hy,pow_succ'] at g
      exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)).mp g
  intro x hx
  have g:=load_any (d:=d+1) h.free (put_lt i hx) nr
  rw [load_step h.lip,←bi.cross_eq h.lip (Nat.pow_pos (prime p).pos) hx] at g
  have e:p*load (a+1) (d+1) r (child z i) x=0:=by omega
  rw [←shift_load (Lip.sub h.lip i) q d r hx]
  exact (mul_eq_zero.mp e).resolve_left (prime p).ne_zero

#print axioms Feasible.quiet_next
end Torus.Pencil
