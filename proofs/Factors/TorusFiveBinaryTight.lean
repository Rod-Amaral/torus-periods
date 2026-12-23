import TorusFloor

/-! Equality in the direction count on a binary torus at its first full height. -/
namespace Torus.Shear
open Finset
open scoped Classical
variable {p a h : ℕ} {f : Ix p a → Point}

private theorem at_most (cap : Cap (p^a) (p^(a+h)) f) (u : Ix p a) (v : Point) :
    (∑ i, mark f u i h v) ≤ 1 := by
  unfold mark
  rw [← card_filter]
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨ui,t,tx,ty⟩ := (mem_filter.mp hi).2
  obtain ⟨uj,s,sx,sy⟩ := (mem_filter.mp hj).2
  by_contra ne
  exact cap u i j ui uj ne ⟨t,s,v.1,v.2,tx,ty,sx,sy⟩

theorem total_at (hp : p.Prime) (cap : Cap (p^a) (p^(a+h)) f) (u : Ix p a) :
    a*(p^a-p^(a-1)) ≤ ∑ i, degree f u i h := by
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
  refine le_trans ?_ (sum_le_sum (fun i _ => one i))
  rw [sum_comm]
  have e : a*(p^a-p^(a-1)) = ∑ _j ∈ range a, (p^a-p^(a-1)) := by simp
  rw [e]
  apply sum_le_sum
  intro j hj
  rw [← sum_filter, filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul]
  exact layer_bound hp cap u (mem_range.mp hj)


variable {g : Ix 2 (a+1) → Point}
abbrev First (g : Ix 2 (a+1) → Point) := Cap (2^(a+1)) (2^(a+1+a)) g
noncomputable abbrev countRay (g : Ix 2 (a+1) → Point) (u : Ix 2 (a+1)) (v : Point) :=
  ∑ i, mark g u i a v

theorem tight (c : First g) (u : Ix 2 (a+1)) :
    (∀ l ∈ range a, ∀ t ∈ units 2 (a+1), countRay g u (t.val,(2:ℤ)^(l+1))=1) ∧
    (∀ t ∈ nonunits 2 (a+1), countRay g u (1,(2:ℤ)^a*t.val)=1) := by
  let S := units 2 (a+1)
  let T := nonunits 2 (a+1)
  let b (l : ℕ) (t : Fin (2^(a+1))) := countRay g u (t.val,(2:ℤ)^(l+1))
  let r (t : Fin (2^(a+1))) := countRay g u (1,(2:ℤ)^a*t.val)
  have bu (l : ℕ) (t : Fin (2^(a+1))) : b l t ≤ 1 := at_most c u _
  have ru (t : Fin (2^(a+1))) : r t ≤ 1 := at_most c u _
  have low := total_at Nat.prime_two c u
  unfold degree at low
  rw [sum_add_distrib,sum_comm (s:=univ) (t:=range a),sum_comm (s:=univ) (t:=T)] at low
  have sw (l : ℕ) : (∑ i, ∑ t ∈ S, mark g u i a (t.val,(2:ℤ)^(l+1))) =
      ∑ t ∈ S, b l t := sum_comm
  change _ ≤ (∑ l ∈ range a, ∑ i, ∑ t ∈ S, mark g u i a (t.val,(2:ℤ)^(l+1))) +
    ∑ t ∈ T, r t at low
  simp_rw [sw] at low
  have cost : (a+1)*(2^(a+1)-2^(a+1-1)) =
      (∑ _l ∈ range a, ∑ _t ∈ S, (1:ℕ)) + ∑ _t ∈ T, (1:ℕ) := by
    obtain ⟨hu,hn⟩ := sizes Nat.prime_two (show 0<a+1 by omega)
    simp only [S,T,sum_const,smul_eq_mul,mul_one,hu,hn,card_range]
    rw [Nat.add_sub_cancel,pow_succ,Nat.succ_mul]
    rw [show 2^a*2-2^a=2^a by omega]
  rw [cost] at low
  have ub (l : ℕ) (_ : l ∈ range a) :
      ∑ t ∈ S, b l t ≤ ∑ _t ∈ S, (1:ℕ) := sum_le_sum (fun t _ => bu l t)
  have ur : ∑ t ∈ T, r t ≤ ∑ _t ∈ T, (1:ℕ) := sum_le_sum (fun t _ => ru t)
  have uall := sum_le_sum ub
  refine ⟨?_,(sum_eq_sum_iff_of_le (fun t (_ : t ∈ T) => ru t)).mp (by omega)⟩
  intro l hl
  have one := (sum_eq_sum_iff_of_le ub).mp (by omega) l hl
  exact (sum_eq_sum_iff_of_le (fun t (_ : t ∈ S) => bu l t)).mp one

#print axioms tight
end Torus.Shear
