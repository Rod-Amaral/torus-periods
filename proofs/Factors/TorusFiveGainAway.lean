import TorusFiveGainActive
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d:ℕ} {r i j k l:ZMod p} {c:ℤ}

theorem NoGain.refill (ha:0<a) (D : NoGain p (a+1) z)
    (h : Feasible p (a+2) (n+3) z)
    (ji:j≠i) (same : root p z j=root p z i) {r:F} (nr:r≠0) :
    ∃ x<p^(a+1), load (a+1) 2 r (child z i) x=p^a := by
  obtain ⟨c,nc,s⟩ := D.sep (by omega) h ji same
  exact (s.release h ji nc).next (D.deny i) (h.restrict i) nr

theorem NoGain.isolate (ha:0<a) (D : NoGain p (a+1) (child z i))
    (h : Feasible p (a+3) (n+4) z)
    (kj:k≠j) (same : root p (child z i) k=root p (child z i) j)
    {r:F} (nr:r≠0) :
    ∃ x<p^(a+1), cross (a+2) 2 r z i (put j x)=0 := by
  obtain ⟨x,hx,full⟩ := D.refill ha (h.restrict i) kj same nr
  have le := load_any (d:=2) h.free (put_lt i (put_lt j hx)) nr
  rw [load_step h.lip,load_step (Lip.sub h.lip i),full,
    pow_succ' p (a+1),pow_succ' p a,mul_add] at le
  exact ⟨x,hx,by omega⟩

theorem NoGain.force (ha:0<a) (D : NoGain p (a+1) (child z i))
    (h : Feasible p (a+3) (n+4) z)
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
  have eq := (D.toDistinctRows.fixed_high h.lip j hx).of_dvd (pow_dvd_pow _ (by decide : 3≤4))
  rw [matchAt,show 0+1+2=2+1 by decide,mul_assoc]
  apply ((Int.ModEq.refl (z (put l y))).sub eq).trans
  rw [hc,pow_succ]
  apply Int.ModEq.mul_left'
  rw [←ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,ZMod.natCast_zmod_val]
  exact (div_mul_cancel₀ _ (sub_ne_zero.mpr li)).symm

theorem NoGain.away (ha:0<a) (D : NoGain p (a+1) (child z i))
    (h : Feasible p (a+3) (n+4) z)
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

theorem NoGain.within (ha:0<a) (D : NoGain p (a+1) (child z i))
    (h : Feasible p (a+3) (n+4) z)
    (kj:k≠j) {y:ℕ} (hy:y<p^(a+1)) :
    ¬z (put i (put j 0)) ≡ z (put i (put k y)) [ZMOD (p:ℤ)^3] := by
  intro e
  have eq := (D.toDistinctRows.fixed_high h.lip k hy).of_dvd (pow_dvd_pow _ (by decide : 3≤4))
  have b := (e.trans eq).symm
  rw [Int.modEq_iff_dvd,dy h.lip,pow_succ'] at b
  apply D.earlier (by omega) (h.restrict i) kj
  rw [Int.modEq_iff_dvd]
  exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)).mp b

#print axioms NoGain.away
end Torus.Pencil
