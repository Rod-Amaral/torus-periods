import TorusFiveTrioJoined
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d D t x y b:ℕ} {r i l:ZMod p} {A N:ℕ} {Z:ℕ→ℤ}


theorem Feasible.live_half (h:Feasible p (a+2) n z)
    (live:¬Quiet p (a+1) (child z i)) (hd:0<d)
    (bi:Prefix p (a+1) d (child z i)) (nr:r≠0) :
    2*cross (a+1) d r z i 0≤p^(a+1) := by
  obtain ⟨x,hx,t⟩:= (bi.dichotomy (Lip.sub h.lip i) r).resolve_left (by
    intro v
    cases d with
    | zero=>omega
    | succ k=>exact live (prefix_quiet (Lip.sub h.lip i) bi v))
  have g:=load_any (d:=d) h.free (put_lt i hx) nr
  rw [load_step h.lip,pow_succ'] at g
  have gg:=Nat.mul_le_mul_left p t
  rw [mul_left_comm] at gg
  rw [bi.cross_eq h.lip (Nat.pow_pos (prime p).pos) hx,pow_succ']
  omega

theorem Feasible.live_next (h:Feasible p (a+2) n z)
    (live:¬Quiet p (a+1) (child z i)) (hd:0<d)
    (bi:Prefix p (a+1) d (child z i)) (bl:Prefix p (a+1) d (child z l))
    (li:l≠i) (eq:z (put i 0)≡z (put l 0) [ZMOD (p:ℤ)^d]) :
    z (put i 0)≡z (put l 0) [ZMOD (p:ℤ)^(d+1)] := by
  obtain ⟨k,ek⟩:=Int.modEq_iff_dvd.mp eq
  by_contra v
  have nz:(k:F)≠0:=by
    intro w
    have g:(p:ℤ)∣k:= (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp w
    exact v (Int.modEq_iff_dvd.mpr (by rw [ek,pow_succ];exact mul_dvd_mul_left _ g))
  let r:=(k:F)/(l-i)
  have nr:r≠0:=div_ne_zero nz (sub_ne_zero.mpr li)
  have bound:=h.live_half live hd bi nr
  have m (y:ℕ) (hy:y∈range (p^(a+1))) :
      matchAt p d 0 r ((put l y:ℤ)-put i 0) (z (put l y)-z (put i 0)) := by
    rw [matchAt,show 0+1+d=d+1 by omega]
    apply ((bl.mod_put h.lip (mem_range.mp hy) (Nat.pow_pos (prime p).pos)).sub
      (Int.ModEq.refl (z (put i 0)))).trans
    rw [ek,mul_assoc,pow_succ]
    apply Int.ModEq.mul_left'
    rw [← ZMod.intCast_eq_intCast_iff]
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,ZMod.natCast_zmod_val]
    exact (div_mul_cancel₀ _ (sub_ne_zero.mpr li)).symm
  have b:p^(a+1)≤cross (a+1) d r z i 0 := by
    rw [cross]
    apply le_trans _ (single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ l))
    rw [sum_congr rfl (g:=fun _=>1) (fun y hy=>ite_eq_left ⟨li,m y hy⟩)]
    simp
  have:=Nat.pow_pos (prime p).pos (n:=a+1)
  omega


#print axioms Feasible.live_next
end Torus.Pencil
