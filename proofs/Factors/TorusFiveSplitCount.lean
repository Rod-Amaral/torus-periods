import TorusFiveRectangle

/-! Every full cap at a width supported on two primes has a decomposition
of its residue multiplicities into complete rows and columns. -/
namespace Torus.Shear
open Finset
variable {p q m n : ℕ}

def stride (m p : ℕ) : ℤ := ↑(m/p)

theorem covered (supp : ∀ l : ℕ, l.Prime → l ∣ m → l = p ∨ l = q) (i j : ℤ) :
    Covers m (stride m p*i) (stride m q*j) := by
  intro g h ne
  obtain ⟨k,e⟩ := h
  have hn : k ≠ 1 := fun r => ne (by rw [e,r,mul_one])
  obtain ⟨l,hl,ld⟩ := Nat.exists_prime_and_dvd hn
  have d : l ∣ m := by rw [e]; exact dvd_mul_of_dvd_right ld g
  have lift : (g:ℤ) ∣ stride m l := by
    obtain ⟨t,ht⟩ := ld
    apply Int.ofNat_dvd.mpr
    rw [e,ht,← mul_assoc,mul_comm g l,mul_assoc,Nat.mul_div_cancel_left _ hl.pos]
    exact dvd_mul_right _ _
  rcases supp l hl d with rfl|rfl
  · exact .inl (dvd_mul_of_dvd_left lift _)
  exact .inr (dvd_mul_of_dvd_left lift _)

theorem support_pair {a b : ℕ} (hp : p.Prime) (hq : q.Prime) :
    ∀ l : ℕ, l.Prime → l ∣ p^a*q^b → l = p ∨ l = q := by
  intro l hl hd
  rcases hl.dvd_mul.mp hd with h|h
  · exact .inl ((Nat.prime_dvd_prime_iff_eq hl hp).mp (hl.dvd_of_dvd_pow h))
  exact .inr ((Nat.prime_dvd_prime_iff_eq hl hq).mp (hl.dvd_of_dvd_pow h))

theorem split_count (hm : 0 < m) (supp : ∀ l : ℕ, l.Prime → l ∣ m → l = p ∨ l = q)
    (f : Fin (2*m) → Point) (cap : Cap m n f) (x y : ℤ) :
    ∃ A B : ℤ → ℕ, ∀ i j : ℤ,
      count m f (x+stride m p*i+stride m q*j) y = A i + B j := by
  classical
  let F (i j : ℤ) := count m f (x+stride m p*i+stride m q*j) y
  have ex : ∃ v : ℕ, ∃ i : ℤ, F i 0 = v := ⟨_,0,rfl⟩
  obtain ⟨t,ht⟩ := Nat.find_spec ex
  have le (i) : F t 0 ≤ F i 0 := by
    rw [ht]
    exact Nat.find_min' ex (show ∃ r : ℤ, F r 0 = F i 0 from ⟨i,rfl⟩)
  refine ⟨fun i => F i 0 - F t 0,fun j => F t j,?_⟩
  intro i j
  have eq : F t 0 + F i j = F i 0 + F t j := by
    have e := rectangle hm (covered supp (i-t) j) f cap (x+stride m p*t) y
    rw [show x+stride m p*t+stride m p*(i-t)=x+stride m p*i by ring] at e
    simpa only [F,mul_zero,add_zero] using e
  change F i j = F i 0 - F t 0 + F t j
  have := le i
  omega

theorem positive (f : Fin (2*m) → Point) (x y : ℤ) :
    0 < count m f x y ↔
      ∃ i, (m:ℤ) ∣ (f i).1-x ∧ (m:ℤ) ∣ (f i).2-y := by
  classical
  unfold count atPoint
  rw [← card_filter,card_pos]
  simp [Finset.Nonempty]

theorem full_line {a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (f : Fin (2*(p^a*q^b)) → Point) (cap : Cap (p^a*q^b) n f)
    (t : Fin (2*(p^a*q^b))) :
    let m := p^a*q^b
    let along (l : ℕ) := ∀ j : ℤ, ∃ i,
      (m:ℤ) ∣ (f i).1-((f t).1+stride m l*j) ∧ (m:ℤ) ∣ (f i).2-(f t).2
    along p ∨ along q := by
  let m := p^a*q^b
  have hm : 0 < m := Nat.mul_pos (Nat.pow_pos hp.pos) (Nat.pow_pos hq.pos)
  obtain ⟨A,B,h⟩ := split_count hm (support_pair hp hq) f cap (f t).1 (f t).2
  have pos : 0 < A 0 + B 0 := by
    rw [← h,mul_zero,mul_zero,add_zero,add_zero,positive]
    exact ⟨t,by simp⟩
  by_cases e : 0 < B 0
  · left
    intro j
    apply (positive _ _ _).mp
    simpa only [mul_zero,add_zero] using (show 0 < count m f
      ((f t).1+stride m p*j+stride m q*0) (f t).2 by rw [h];omega)
  right
  intro j
  apply (positive _ _ _).mp
  simpa only [mul_zero,add_zero] using (show 0 < count m f
    ((f t).1+stride m p*0+stride m q*j) (f t).2 by rw [h];omega)

#print axioms split_count
#print axioms full_line
end Torus.Shear
