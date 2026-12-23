import TorusFiveFallWhole
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p

theorem third_lock (ho : 2<p) (h : Critical p (a+4) z)
    (act : Active (root p z)) {i l:F} (li : l≠i) (same : root p z l=root p z i)
    {x y:ℕ} (hx:x<p^(a+3)) (hy:y<p^(a+3)) :
    z (put l y) ≡ z (put i x) [ZMOD (p:ℤ)^3] := by
  let w := nextGraph p (a+3) z
  have q (t:F) := no_second h.lip h.free act t
  have C (t:F) : Critical p (a+3) (w t) := reduce h t (q t)
  have f : ¬Active (root p (w i)) := fun e => li (singleton ho h act e same)
  have g : ¬Active (root p (w l)) := fun e => li.symm (singleton ho h act e same.symm)
  suffices eq : root p (w l) 0=root p (w i) 0 by
    have e := (ZMod.intCast_eq_intCast_iff (w l y) (w i x) p).mp
      (((flat_const (C l).lip g y).trans eq).trans (flat_const (C i).lip f x).symm)
    rw [Int.modEq_iff_dvd,cross_diff ho h (q l) same.symm hy hx,pow_succ]
    exact mul_dvd_mul_left _ (Int.modEq_iff_dvd.mp e)
  by_contra ne
  let r : F := (root p (w l) 0-root p (w i) 0)/(l-i)
  have nr : r≠0 := div_ne_zero (sub_ne_zero.mpr ne) (sub_ne_zero.mpr li)
  apply not_quiet ho (C i)
  apply quiet_of_gap (C i).lip f (r:=r)
  intro u hu
  change load (a+3) 1 r (Torus.Tree.cut p (a+3) (child z i)) u=0
  rw [←shift_load (Lip.sub h.lip i) (q i) 1 r hu]
  apply whole_branch h.free h.lip nr li hu
  intro v hv
  rw [matchAt,cross_diff ho h (q i) same hu hv,mul_assoc,
    show 0+1+2=2+1 by decide,pow_add,pow_one]
  apply Int.ModEq.mul_left'
  rw [←ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,
    ZMod.natCast_zmod_val]
  change ((w l v:F)-w i u)=r*(l-i)
  rw [flat_const (C l).lip g,flat_const (C i).lip f]
  exact (div_mul_cancel₀ _ (sub_ne_zero.mpr li)).symm

#print axioms third_lock
end Torus.Pencil
