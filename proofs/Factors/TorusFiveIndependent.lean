import TorusFiveResidues

/-! Distinct subset shifts are detected by isolating one prime. -/
namespace Torus.Shear
open Finset
variable {m p : ℕ}

theorem isolator (hp : p ∈ m.primeFactors) :
    ∃ d : ℕ, ¬p ∣ d ∧ ∀ q ∈ m.primeFactors, q ≠ p → q ∣ d := by
  let s := m.primeFactors.erase p
  have pp := (Nat.mem_primeFactors.mp hp).1
  have h (t : Finset ℕ) (ht : t ⊆ s) : ¬p ∣ ∏ q ∈ t, q := by
    induction t using Finset.induction_on with
    | empty => simpa only [prod_empty] using pp.not_dvd_one
    | @insert q t qt ih =>
      have ⟨ne,hq⟩ := mem_erase.mp (ht (mem_insert_self _ _))
      have prime := (Nat.mem_primeFactors.mp hq).1
      rw [prod_insert qt,pp.dvd_mul]
      exact fun hOr => hOr.elim (fun h => ne ((Nat.prime_dvd_prime_iff_eq pp prime).mp h).symm)
        (ih ((subset_insert _ _).trans ht))
  refine ⟨_,h s (Subset.refl _),fun q hq ne => ?_⟩
  exact dvd_prod_of_mem (fun q : ℕ => q) (mem_erase.mpr ⟨ne,hq⟩)

def displacement (m : ℕ) (t : Finset ℕ) (k : ℕ) : ℤ :=
  ∑ q ∈ t, stride m q*(k:ℤ)

theorem isolate {d : ℕ} (cover : ∀ q ∈ m.primeFactors, q ≠ p → q ∣ d)
    {t : Finset ℕ} (ht : t ⊆ m.primeFactors) (k : ℕ) :
    (m:ℤ) ∣ d*displacement m t k - stride m p*(d:ℤ)*(if p ∈ t then (k:ℤ) else 0) := by
  have eq : stride m p*(d:ℤ)*(if p ∈ t then (k:ℤ) else 0) =
      ∑ q ∈ t, if q = p then stride m p*(d:ℤ)*k else 0 := by
    rw [sum_ite_eq']
    split <;> simp
  rw [eq,displacement,mul_sum,← sum_sub_distrib]
  apply Finset.dvd_sum
  intro q hq
  by_cases ne : q = p
  · subst q
    rw [ite_eq_left rfl]
    convert dvd_zero (m:ℤ) using 1
    ring
  rw [ite_eq_right ne,sub_zero]
  have dq := (Nat.mem_primeFactors.mp (ht hq)).2.1
  obtain ⟨a,rfl⟩ := cover q (ht hq) ne
  refine ⟨(a:ℤ)*k,?_⟩
  have em : (q:ℤ)*stride m q = m := by
    unfold stride
    rw [← Nat.cast_mul,Nat.mul_div_cancel' dq]
  rw [Nat.cast_mul]
  linear_combination (a:ℤ)*k*em

theorem separate {t u : Finset ℕ} (ht : t ⊆ m.primeFactors) (hu : u ⊆ m.primeFactors)
    (tn : t.Nonempty) {i j : ℕ} (ij : j < i) (hi : i < m.minFac) :
    ¬(m:ℤ) ∣ displacement m t i - displacement m u j := by
  intro div
  obtain ⟨p,hp⟩ := tn
  obtain ⟨d,nd,cover⟩ := isolator (ht hp)
  have h := dvd_sub (dvd_mul_of_dvd_right div (d:ℤ))
    (dvd_sub (isolate cover ht i) (isolate cover hu j))
  rw [ite_eq_left hp] at h
  obtain ⟨pp,pd,pm⟩ := Nat.mem_primeFactors.mp (ht hp)
  let z : ℕ := if p ∈ u then j else 0
  have eq : (if p ∈ u then (j:ℤ) else 0) = (z:ℤ) := by simp [z]
  have zi : z < i := by unfold z;split <;> omega
  have e : (m:ℤ) ∣ stride m p*(↑(d*(i-z)):ℤ) := by
    rw [eq] at h
    rw [Nat.cast_mul,Nat.cast_sub zi.le]
    convert h using 1
    ring
  have str : stride m p*(p:ℤ) = m := by
    rw [stride,← Nat.cast_mul,Nat.div_mul_cancel pd]
  have nz : stride m p ≠ 0 :=
    Int.ofNat_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero pm) pd) pp.pos).ne'
  have di : p ∣ d*(i-z) := by
    apply Int.ofNat_dvd.mp
    apply Int.dvd_of_mul_dvd_mul_left nz
    rw [str]
    exact e
  have le := Nat.minFac_le_of_dvd pp.two_le pd
  have := Nat.eq_zero_of_dvd_of_lt ((pp.dvd_mul.mp di).resolve_left nd) (by omega)
  omega

#print axioms separate
end Torus.Shear
