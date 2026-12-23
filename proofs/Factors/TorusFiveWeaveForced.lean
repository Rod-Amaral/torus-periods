import TorusFiveWeaveFull
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {i j k l : ZMod p}

theorem DistinctRows.fixed_high (D : DistinctRows p a (child z i)) (lip:Lip p z)
    (j:F) {x:ℕ} (hx:x<p^a) :
    z (put i (put j x)) ≡ z (put i (put j 0)) [ZMOD (p:ℤ)^4] := by
  rw [Int.modEq_iff_dvd,dy lip,pow_succ']
  exact mul_dvd_mul_left _ (Int.modEq_iff_dvd.mp (D.fixed j x hx))

theorem DistinctRows.force (ha:0<a) (D : DistinctRows p (a+1) (child z i))
    (h : Feasible p (a+3) (heightIndex p (a+1)+4) z)
    (kj:k≠j) (same : root p (child z i) k=root p (child z i) j)
    (li:l≠i) {y:ℕ} (hy:y<p^(a+2))
    (e : z (put i (put j 0)) ≡ z (put l y) [ZMOD (p:ℤ)^2]) :
    z (put i (put j 0)) ≡ z (put l y) [ZMOD (p:ℤ)^3] := by
  obtain ⟨c,hc⟩ := Int.modEq_iff_dvd.mp e
  by_contra no
  have nc : (c:F)≠0 := by
    intro zz
    apply no
    rw [Int.modEq_iff_dvd,hc,pow_succ]
    apply mul_dvd_mul_left
    rw [←Int.modEq_zero_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_zero]
    exact zz
  let r:F := (c:F)/(l-i)
  have nr : r≠0 := div_ne_zero nc (sub_ne_zero.mpr li)
  obtain ⟨x,hx,zero⟩ := D.isolate ha h kj same nr
  apply no_match li hy zero
  have eq := (D.fixed_high h.lip j hx).of_dvd (pow_dvd_pow _ (by decide : 3≤4))
  rw [matchAt,show 0+1+2=2+1 by decide,mul_assoc]
  apply ((Int.ModEq.refl (z (put l y))).sub eq).trans
  rw [hc,pow_succ]
  apply Int.ModEq.mul_left'
  rw [←ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,ZMod.natCast_zmod_val]
  exact (div_mul_cancel₀ _ (sub_ne_zero.mpr li)).symm

#print axioms DistinctRows.force
end Torus.Pencil
