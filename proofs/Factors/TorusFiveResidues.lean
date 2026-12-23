import TorusFiveEscape
namespace Torus.Shear
open Finset
variable {m n : ℕ}

theorem stride_cover (hm : 0 < m) {g : ℕ} (h : g ∣ m) (ne : g ≠ m) :
    ∃ p ∈ m.primeFactors, (g:ℤ) ∣ stride m p := by
  obtain ⟨k,e⟩ := h
  have hn : k ≠ 1 := fun r => ne (by rw [e,r,mul_one])
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd hn
  have d : p ∣ m := by rw [e]; exact dvd_mul_of_dvd_right pd g
  refine ⟨p,Nat.mem_primeFactors.mpr ⟨hp,d,hm.ne'⟩,Int.ofNat_dvd.mpr ?_⟩
  rw [Nat.dvd_div_iff_mul_dvd d,mul_comm p]
  exact e.symm ▸ (mul_dvd_mul_left g pd)

def charge (m : ℕ) (x y : ℤ) : ℤ :=
  1 + (m:ℤ) * (atPoint m x y:ℤ) - (hits m x y:ℤ)

theorem charge_period (hm : 1 < m) (x y : ℤ) (k : ℕ → ℤ) :
    ∃ p ∈ m.primeFactors, ∀ a,
      charge m (x-(a+stride m p*k p)) y = charge m (x-a) y := by
  have pos := Nat.zero_lt_of_lt hm
  by_cases hy : (m:ℤ) ∣ y
  · have eq : y.gcd m = m :=
      Nat.dvd_antisymm (Int.ofNat_dvd.mp (Int.gcd_dvd_right _ _)) (Int.dvd_gcd hy dvd_rfl)
    have one (w) : charge m w y = 1 := by
      simp only [charge,hits_eq pos,eq,atPoint,hy,and_true]
      split <;> simp
    exact ⟨m.minFac, Nat.mem_primeFactors.mpr
      ⟨Nat.minFac_prime hm.ne',Nat.minFac_dvd _,pos.ne'⟩,by simp [one]⟩
  have ne : y.gcd m ≠ m := fun e => hy (e ▸ (Int.gcd_dvd_left y (m:ℤ)))
  obtain ⟨p,hp,h⟩ := stride_cover pos (Int.ofNat_dvd.mp (Int.gcd_dvd_right _ _)) ne
  refine ⟨p,hp,fun a => ?_⟩
  simp only [charge,sub_add_eq_sub_sub,shift_hits pos (x-a) y _ (dvd_mul_of_dvd_left h (k p)),
    atPoint,hy,and_false,ite_false]

theorem charge_mass (hm : 0 < m) (f : Fin (2*m) → Point) (cap : Cap m n f) (x y : ℤ) :
    ∑ i, charge m ((f i).1-x) ((f i).2-y) = (m:ℤ)*count m f x y := by
  simp only [charge,sum_sub_distrib,sum_add_distrib,← mul_sum,← Nat.cast_sum,
    mass hm f cap y x,count,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

theorem grid_escape (hm : 1 < m) (f : Fin (2*m) → Point) (cap : Cap m n f)
    (x y : ℤ) (hit : 0 < count m f x y) (k : ℕ → ℤ) :
    ∃ t ⊆ m.primeFactors, t.Nonempty ∧
      0 < count m f (x+∑ p ∈ t, stride m p*k p) y := by
  have pos := Nat.zero_lt_of_lt hm
  let F (i : Fin (2*m)) (a : ℤ) := charge m ((f i).1-a) ((f i).2-y)
  have nz : ∑ i, F i x ≠ 0 := by
    unfold F
    rw [charge_mass pos f cap]
    positivity
  obtain ⟨t,ht,tn,ne⟩ := escape m.primeFactors (fun p => stride m p*k p) F x
    (fun i => Or.inr (charge_period hm _ _ k)) nz
  refine ⟨t,ht,tn,Nat.pos_of_ne_zero fun eq => ?_⟩
  unfold F at ne
  exact ne (by rw [charge_mass pos f cap,eq,Nat.cast_zero,mul_zero])

#print axioms grid_escape
end Torus.Shear
