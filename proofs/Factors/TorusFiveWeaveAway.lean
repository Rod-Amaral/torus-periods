import TorusFiveWeaveForced
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {i j k l : ZMod p}

theorem DistinctRows.away (ha:0<a) (D : DistinctRows p (a+1) (child z i))
    (h : Feasible p (a+3) (heightIndex p (a+1)+4) z)
    (kj:k≠j) (same : root p (child z i) k=root p (child z i) j)
    (li:l≠i) {y:ℕ} (hy:y<p^(a+2)) :
    ¬z (put i (put j 0)) ≡ z (put l y) [ZMOD (p:ℤ)^2] := by
  intro e
  have eq : z (put i (put k 0)) ≡ z (put i (put j 0)) [ZMOD (p:ℤ)^2] := by
    rw [Int.modEq_iff_dvd,dy h.lip,sq]
    apply mul_dvd_mul_left
    rw [←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,residue (Lip.sub h.lip i),
      residue (Lip.sub h.lip i),same]
  have ej := D.force ha h kj same li hy e
  have ek := D.force ha h kj.symm same.symm li hy (eq.trans e)
  have both := ek.trans ej.symm
  rw [Int.modEq_iff_dvd,dy h.lip,pow_succ'] at both
  apply D.earlier (by omega) (h.restrict i) kj
  rw [Int.modEq_iff_dvd]
  exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)).mp both

theorem DistinctRows.within (ha:0<a) (D : DistinctRows p (a+1) (child z i))
    (h : Feasible p (a+3) (heightIndex p (a+1)+4) z)
    (kj:k≠j) {y:ℕ} (hy:y<p^(a+1)) :
    ¬z (put i (put j 0)) ≡ z (put i (put k y)) [ZMOD (p:ℤ)^3] := by
  intro e
  have eq := (D.fixed_high h.lip k hy).of_dvd (pow_dvd_pow _ (by decide : 3≤4))
  have b := (e.trans eq).symm
  rw [Int.modEq_iff_dvd,dy h.lip,pow_succ'] at b
  apply D.earlier (by omega) (h.restrict i) kj
  rw [Int.modEq_iff_dvd]
  exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)).mp b

#print axioms DistinctRows.away
#print axioms DistinctRows.within
end Torus.Pencil
