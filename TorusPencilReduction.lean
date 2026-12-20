import TorusPencilSecond
import TorusTreeSelect
import TorusTransfer

/-! A necessary condition for attaining the lower bound at p^a, a ≥ 4. -/
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a : ℕ} [Fact p.Prime] {z : ℕ → ℤ}

theorem choose_critical {f : Fin (2*p^a) → Point}
    (cap : Cap (p^a) (p^(2*a+1)) f) : ∃ z, Critical p a z := by
  obtain ⟨g,gx,gy⟩ := choose_rows cap (le_refl a)
  have ex (x : ℕ) : (x:ℤ) ≡ (f (g x)).1 [ZMOD (p^a:ℕ)] := by
    rw [Int.modEq_iff_dvd,Nat.cast_pow]
    exact gx x
  have inj (x y : ℕ) (hx : x < p^a) (hy : y < p^a) (ne : x ≠ y) : g x ≠ g y := by
    intro e
    have q := ex x
    rw [e] at q
    exact ne ((Int.natCast_modEq_iff.mp (q.trans (ex y).symm)).eq_of_lt_of_lt hx hy)
  have d (x : ℕ) : (p:ℤ) ∣ (f (g x)).2 - (f (g 0)).2 := by
    simpa using gy 0 (Nat.zero_le _) 0 x (by simp)
  choose v hv using d
  let z (x : ℕ) := v (x%p^a)
  refine ⟨z,?_,?_⟩
  · intro j x y h
    by_cases le : a ≤ j
    · have eq : x%p^a = y%p^a := Digits.mod_nat.mp ((pow_dvd_pow _ le).trans h)
      simp [z,eq]
    have hj : j ≤ a := by omega
    have h' : (p:ℤ)^j ∣ (↑(y%p^a):ℤ)-↑(x%p^a) := by
      rw [Digits.mod_nat]
      unfold Nat.ModEq
      rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p hj),Nat.mod_mod_of_dvd _ (pow_dvd_pow p hj)]
      exact Digits.mod_nat.mp h
    apply Int.dvd_of_mul_dvd_mul_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)
    unfold z
    rw [← pow_succ',mul_sub,← hv,← hv,sub_sub_sub_cancel_right]
    exact gy j hj _ _ h'
  · intro i hi j hj l hl ij il jl
    rintro ⟨r,s,t,u,rx,ry,sx,sy⟩
    simp only [pt,z,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hl,
      ← hv,sub_sub_sub_cancel_right] at ry sy
    exact cap _ _ _ (inj _ _ hi hj ij) (inj _ _ hi hl il) (inj _ _ hj hl jl)
      ⟨r,s,t,u,((ex j).sub (ex i)).symm.trans rx,ry,((ex l).sub (ex i)).symm.trans sx,sy⟩

theorem repeats (ho : 2 < p) (h : Critical p (a+1) z) :
    ∃ i l, l ≠ i ∧ root p z l = root p z i := by
  by_contra! no
  let f := root p z
  have one (i) : (part f i).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro x hx y hy
    by_contra ne
    exact no y x ne ((mem_part.mp hx).trans (mem_part.mp hy).symm)
  have cap (t i) : (part (shear f t) i).card ≤ 2 := by
    by_cases e : t = 0
    · rw [e,show shear f 0 = f by ext x; simp [shear]]
      exact (one i).trans (by decide)
    have eq : rays f i t = (part (shear f t) i).erase i := by ext x; simp [rays]
    have ub : (rays f i t).card ≤ 1 := by
      have pos := Nat.pow_pos (prime p).pos (n:=a)
      have ld := load_any (d:=0) h.free (put_lt i pos) e
      rw [unit_step h.lip] at ld
      apply Nat.le_of_mul_le_mul_right _ pos
      rw [one_mul]
      exact (Nat.le_add_right _ _).trans ld
    have d := card_erase_add_one (show i ∈ part (shear f t) i from mem_part.mpr rfl)
    rw [← eq] at d
    omega
  have size := arc_repeats ho f cap
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < (repeated f).card)
  have e := (mem_filter.mp hi).2
  have := one i
  omega

def Flat (p a : ℕ) [Fact p.Prime] := ∃ z, Critical p a z ∧ ¬Active (root p z)

theorem alternatives (ho : 2 < p) (h : Critical p (a+4) z) :
    Flat p (a+4) ∨ Flat p (a+3) := by
  by_cases act : Active (root p z)
  · obtain ⟨i,l,li,same⟩ := repeats ho h
    exact Or.inr ⟨_,branches h act i,fun act' => li (singleton ho h act act' same)⟩
  exact Or.inl ⟨_,h,act⟩

theorem period_requires_flat (ho : 2 < p)
    (period : SetPeriod (p^(a+4)) (p^(2*(a+4)+1))) :
    Flat p (a+4) ∨ Flat p (a+3) := by
  have hp := prime p
  have ha : 0 < a+4 := by omega
  have hm := Nat.one_lt_pow ha.ne' hp.one_lt
  have full := full_component hm ((setPeriod_iff hm).mp period)
    (show p ∈ (p^(a+4)).primeFactors by rw [Nat.primeFactors_prime_pow ha.ne' hp]; simp)
  have he : ordProj[p] (p^(a+4)) = p^(a+4) := by rw [Nat.factorization_pow_self hp]
  rw [he,Nat.factorization_pow_self hp] at full
  have ex := tau_spec (Nat.pow_pos hp.pos (n:=a+4)) (Nat.pow_pos hp.pos (n:=2*(a+4)+1))
  rw [full] at ex
  obtain ⟨_,cap⟩ := ex
  obtain ⟨_,h⟩ := choose_critical cap
  exact alternatives ho h

#print axioms alternatives
#print axioms period_requires_flat
end Torus.Pencil
