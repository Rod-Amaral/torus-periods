import TorusFiveFallSharp
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {i j k l : ZMod p}

structure DistinctRows (p a:ℕ) [Fact p.Prime] (w:ℕ→ℤ) : Prop where
  fixed : ∀ i:ZMod p, ∀ x<p^a, w (put i x) ≡ w (put i 0) [ZMOD (p:ℤ)^3]
  diff : ∀ i j:ZMod p, j≠i → ¬ w (put j 0) ≡ w (put i 0) [ZMOD (p:ℤ)^3]

theorem DistinctRows.earlier (ha:1<a) (D : DistinctRows p a z)
    (h : Feasible p (a+1) (heightIndex p a+3) z)
    (ji:j≠i) : ¬z (put j 0) ≡ z (put i 0) [ZMOD (p:ℤ)^2] := by
  intro e
  obtain ⟨c,hc⟩ := Int.modEq_iff_dvd.mp e.symm
  have nc : (c:F)≠0 := by
    intro zz
    apply D.diff i j ji
    symm
    rw [Int.modEq_iff_dvd,hc,pow_succ]
    apply mul_dvd_mul_left
    rw [←Int.modEq_zero_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_zero]
    exact zz
  have s : Separated a 2 z i j c := by
    intro x hx y hy
    rw [←hc]
    exact (D.fixed j y hy).sub (D.fixed i x hx)
  have := s.sharp ha h ji nc
  omega

theorem DistinctRows.sep (ha:1<a) (D : DistinctRows p a z)
    (h : Feasible p (a+1) (heightIndex p a+3) z)
    (ji:j≠i) (same : root p z j=root p z i) :
    ∃ c:ℤ, (c:F)≠0 ∧ Separated a 1 z i j c := by
  have e : z (put i 0) ≡ z (put j 0) [ZMOD p] := by
    rw [←ZMod.intCast_eq_intCast_iff,residue h.lip,residue h.lip,same]
  obtain ⟨c,hc⟩ := Int.modEq_iff_dvd.mp e
  have nc : (c:F)≠0 := by
    intro zz
    apply D.earlier ha h ji
    symm
    rw [Int.modEq_iff_dvd,hc,sq]
    apply mul_dvd_mul_left
    rw [←Int.modEq_zero_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_zero]
    exact zz
  refine ⟨c,nc,?_⟩
  intro x hx y hy
  rw [pow_one,←hc]
  exact ((D.fixed j y hy).sub (D.fixed i x hx)).of_dvd (pow_dvd_pow _ (by decide))

#print axioms DistinctRows.earlier
#print axioms DistinctRows.sep
end Torus.Pencil
