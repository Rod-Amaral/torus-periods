import TorusFiveGainRelease
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d:ℕ} {r i j k l:ZMod p} {c:ℤ}

structure NoGain (p a:ℕ) [Fact p.Prime] (z:ℕ→ℤ) extends DistinctRows p a z where
  deny : ∀ i:ZMod p, ¬CanCut p (a-1) 3 (child z i)

theorem NoGain.earlier (ha:1<a) (D : NoGain p a z)
    (h : Feasible p (a+1) (n+3) z)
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
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a≠0 by omega)
  exact D.deny i (s.release h ji nc)

theorem NoGain.sep (ha:1<a) (D : NoGain p a z)
    (h : Feasible p (a+1) (n+3) z)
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

theorem NoGain.nonquiet (ha:1<a) (D : NoGain p a z)
    (h : Feasible p (a+1) (n+3) z) (odd:2<p) :
    ¬Quiet p (a+1) z := by
  intro q
  obtain ⟨u,v,ne,e⟩ := (h.cut q).duplicate odd
  apply D.earlier ha h ne
  rw [←residue (cut_lip h.lip q) v 0,←residue (cut_lip h.lip q) u 0,
    ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd] at e
  have pos := Nat.pow_pos (prime p).pos (n:=a)
  rw [Int.modEq_iff_dvd,cut_diff h.lip q (put_lt v pos) (put_lt u pos),sq]
  exact mul_dvd_mul_left _ e

theorem NoGain.active (ha:1<a) (D : NoGain p a z)
    (h : Feasible p (a+1) (n+3) z) (odd:2<p) :
    Active (root p z) := by
  by_contra flat
  apply D.nonquiet ha h odd
  apply all_quiet h.lip flat
  intro i
  obtain ⟨j,ji⟩ := exists_ne i
  have same : root p z j=root p z i := by by_contra v;exact flat ⟨j,i,v⟩
  obtain ⟨c,nc,s⟩ := D.sep ha h ji same
  obtain ⟨r,ar⟩ := s.absent h ji nc
  exact prefix_quiet (Lip.sub h.lip i) (s.initial h.lip) ar

#print axioms NoGain.active
end Torus.Pencil
