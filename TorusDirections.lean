import TorusLayers
import Mathlib.Data.Nat.Prime.Int

/-!
# Short directions through a point on a prime-power torus

On p^a by p^(a+h) use (t,p^i), 1 ≤ i ≤ h, for units t modulo
p^a, and (1,p^h t) for nonunits. Points whose x-difference has
order j and y-difference has order greater than j use p^j directions.
-/
namespace Torus.Shear
open Finset
open scoped Classical

variable {p a h j : ℕ} {f : Ix p a → Point} {u i : Ix p a}

def OnRay (m n : ℕ) (A B v : Point) : Prop :=
  ∃ k : ℤ, B.1 - A.1 ≡ k*v.1 [ZMOD m] ∧ B.2 - A.2 ≡ k*v.2 [ZMOD n]

noncomputable def mark (f : Ix p a → Point) (u i : Ix p a) (h : ℕ) (v : Point) : ℕ :=
  if u ≠ i ∧ OnRay (p^a) (p^(a+h)) (f u) (f i) v then 1 else 0

noncomputable def degree (f : Ix p a → Point) (u i : Ix p a) (h : ℕ) : ℕ :=
  (∑ l ∈ range h, ∑ t ∈ units p a, mark f u i h (t.val,(p:ℤ)^(l+1))) +
  ∑ t ∈ nonunits p a, mark f u i h (1,(p:ℤ)^h*t.val)

private theorem mark_bound (cap : Cap (p^a) (p^(a+h)) f) (u : Ix p a) (v : Point) :
    (∑ i, mark f u i h v) ≤ 1 := by
  unfold mark
  rw [← card_filter]
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨ui,t,tx,ty⟩ := (mem_filter.mp hi).2
  obtain ⟨uj,s,sx,sy⟩ := (mem_filter.mp hj).2
  by_contra ne
  exact cap u i j ui uj ne ⟨t,s,v.1,v.2,tx,ty,sx,sy⟩

theorem degree_bound (hp : p.Prime) (ha : 0 < a) (cap : Cap (p^a) (p^(a+h)) f) (u : Ix p a) :
    (∑ i, degree f u i h) ≤ h*(p^a-p^(a-1)) + p^(a-1) := by
  obtain ⟨hu,hn⟩ := sizes hp ha
  unfold degree
  rw [sum_add_distrib,← hu,← hn]
  apply Nat.add_le_add
  · rw [sum_comm]
    have he : h * (units p a).card = ∑ _l ∈ range h, (units p a).card := by simp
    rw [he]
    apply sum_le_sum
    intro l _
    rw [sum_comm]
    simpa using sum_le_card_nsmul (units p a)
      (fun t => ∑ i, mark f u i h (t.val,(p:ℤ)^(l+1))) 1
      (fun _ _ => mark_bound cap u _)
  · rw [sum_comm]
    simpa using sum_le_card_nsmul (nonunits p a)
      (fun t => ∑ i, mark f u i h (1,(p:ℤ)^h*t.val)) 1
      (fun _ _ => mark_bound cap u _)

private theorem cases_y (p j h : ℕ) {y : ℤ} (hy : (p:ℤ)^(j+1) ∣ y) :
    (∃ z, y = z*(p:ℤ)^h ∧ (p:ℤ)^(j+1) ∣ z) ∨
    ∃ l < h, ∃ z, y = z*(p:ℤ)^(l+1) ∧ (p:ℤ)^j ∣ z ∧ ¬(p:ℤ)^(j+1) ∣ z := by
  induction h with
  | zero => exact Or.inl ⟨y,by simp,hy⟩
  | succ h ih =>
    rcases ih with ⟨z,e,d⟩|⟨l,hl,t⟩
    · rw [pow_succ'] at d
      obtain ⟨r,rfl⟩ := d
      let w := (p:ℤ)^j*r
      have he : y = w*(p:ℤ)^(h+1) := by rw [e,pow_succ]; unfold w; ring
      by_cases hw : (p:ℤ)^(j+1) ∣ w
      · exact Or.inl ⟨w,he,hw⟩
      · exact Or.inr ⟨h,lt_add_one _,w,he,dvd_mul_right _ _,hw⟩
    · exact Or.inr ⟨l,by omega,t⟩

/-- Count a subfamily by solving one scalar congruence. -/
private theorem charged (hp : p.Prime) (hj : j < a) (ne : u ≠ i)
    {x y : ℤ} (hx : (p:ℤ)^j ∣ x) (hy : (p:ℤ)^j ∣ y) (ny : ¬ (p:ℤ)^(j+1) ∣ y)
    (s : Finset (Fin (p^a))) (v : Fin (p^a) → Point)
    (hit : ∀ t : Fin (p^a), x ≡ (t.val:ℤ)*y [ZMOD (p^a:ℕ)] →
      t ∈ s ∧ OnRay (p^a) (p^(a+h)) (f u) (f i) (v t)) :
    p^j ≤ ∑ t ∈ s, mark f u i h (v t) := by
  have he : hits (p^a) x y = p^j := by
    rw [hits_eq (Nat.pow_pos hp.pos),gcd_at hp hj hy ny]
    simp only [Nat.cast_pow,hx,↓reduceIte]
  apply le_trans he.symm.le
  unfold hits
  have hr : ∑ t : Fin (p^a), (if x ≡ (t.val:ℤ)*y [ZMOD (p^a:ℕ)] then 1 else 0 : ℕ) =
      ∑ t ∈ s, (if x ≡ (t.val:ℤ)*y [ZMOD (p^a:ℕ)] then 1 else 0 : ℕ) := by
    symm
    apply sum_subset (subset_univ _)
    intro t _ ht
    split
    next ht' => exact (ht (hit t ht').1).elim
    · rfl
  rw [hr]
  apply sum_le_sum
  intro t _
  split
  next ht =>
    unfold mark
    split
    · exact le_rfl
    next no => exact (no ⟨ne,(hit t ht).2⟩).elim
  · exact Nat.zero_le _

theorem degree_ge (hp : p.Prime) (hj : j < a) (h : ℕ) (hi : i ∈ selected p a j f u) :
    p^j ≤ degree f u i h := by
  obtain ⟨hx,nx,hy⟩ := (mem_filter.mp hi).2
  have ne : u ≠ i := by rintro rfl; exact nx (by simp)
  have div : (p:ℤ)^(j+1) ∣ ↑(p^a : ℕ) := by rw [Nat.cast_pow]; exact pow_dvd_pow _ hj
  rcases cases_y p j h hy with ⟨z,e,hz⟩|⟨l,hl,z,e,hz,nz⟩
  · apply le_trans _ (Nat.le_add_left _ _)
    apply charged hp hj ne ((pow_dvd_pow _ (Nat.le_succ j)).trans hz) hx nx
    intro t ht
    have d := (ht.of_dvd div).dvd_iff.mp hz
    obtain ⟨w,ew⟩ := hx
    have nt : ¬ (p:ℤ) ∣ w := by
      intro dw
      exact nx (ew.symm ▸ (by rw [pow_succ]; exact mul_dvd_mul (dvd_refl _) dw :
        (p:ℤ)^(j+1) ∣ (p:ℤ)^j * w))
    rw [ew,pow_succ,mul_left_comm (t.val:ℤ)] at d
    have dt := Int.dvd_of_mul_dvd_mul_left
      (pow_ne_zero j (Int.natCast_ne_zero.mpr hp.ne_zero)) d
    refine ⟨mem_filter.mpr ⟨mem_univ _,((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd dt).resolve_right nt⟩,
      (f i).1-(f u).1,by simp,?_⟩
    dsimp
    rw [e,pow_add, ← Nat.cast_pow p a,
      show ((f i).1-(f u).1) * ((p:ℤ)^h*t.val) =
        (t.val*((f i).1-(f u).1))*(p:ℤ)^h by ring]
    exact ht.mul_right'
  · refine le_trans ?_ (Nat.le_add_right _ _)
    refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hl))
    apply charged hp hj ne hx hz nz
    intro t ht
    refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,z,by simpa [mul_comm] using ht,by rw [e]⟩
    intro dt
    exact nx ((ht.of_dvd div).dvd_iff.mpr (by rw [pow_succ']; exact mul_dvd_mul dt hz))

theorem price (hp : p.Prime) (ha : 0 < a) (cap : Cap (p^a) (p^(a+h)) f) :
    a*(p^a-p^(a-1)) ≤ h*(p^a-p^(a-1)) + p^(a-1) := by
  let u : Ix p a := ⟨0,Nat.mul_pos (by decide) (Nat.pow_pos hp.pos)⟩
  have one (i : Ix p a) :
      (∑ j ∈ range a, if i ∈ selected p a j f u then p^j else 0) ≤ degree f u i h := by
    by_cases hsel : ∃ j ∈ range a, i ∈ selected p a j f u
    · obtain ⟨j,hj,hij⟩ := hsel
      rw [sum_eq_single_of_mem j hj]
      · simpa only [hij,↓reduceIte] using degree_ge hp (mem_range.mp hj) h hij
      intro k _ hkj
      split
      next hik =>
        obtain ⟨x,nx,_⟩ := (mem_filter.mp hij).2
        obtain ⟨y,ny,_⟩ := (mem_filter.mp hik).2
        rcases lt_or_gt_of_ne hkj with lt|lt
        · exact (ny ((pow_dvd_pow _ lt).trans x)).elim
        · exact (nx ((pow_dvd_pow _ lt).trans y)).elim
      · rfl
    · rw [sum_eq_zero]
      · exact Nat.zero_le _
      intro j hj
      split
      next he => exact (hsel ⟨j,hj,he⟩).elim
      · rfl
  refine le_trans ?_ ((sum_le_sum (fun i _ => one i)).trans (degree_bound hp ha cap u))
  rw [sum_comm]
  have e : a*(p^a-p^(a-1)) = ∑ _j ∈ range a, (p^a-p^(a-1)) := by simp
  rw [e]
  apply sum_le_sum
  intro j hj
  rw [← sum_filter, filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul]
  exact layer_bound hp cap u (mem_range.mp hj)

#print axioms price
end Torus.Shear
