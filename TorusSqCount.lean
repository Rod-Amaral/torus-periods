import TorusSqGraph

/-! Count line incidences in two families of directions. -/
namespace Torus.Square
open Finset
variable {p : ℕ} {z : Ix p → ℤ}

def hits (S : Finset (Ix p)) (F : Ix p → Ix p → ℤ) (i j : Ix p) :=
  (S.filter fun t => F t j = F t i).card

@[simp] theorem hits_self (S : Finset (Ix p)) (F : Ix p → Ix p → ℤ) (i : Ix p) :
    hits S F i i = S.card := by simp [hits]

theorem total (S : Finset (Ix p)) (F : Ix p → Ix p → ℤ) (i : Ix p) :
    (∑ j, hits S F i j) = ∑ t ∈ S, (part (F t) i).card := by
  simp only [hits,part,card_filter]
  rw [sum_comm]

theorem full {S : Finset (Ix p)} {F : Ix p → Ix p → ℤ} {i : Ix p}
    (bound : ∀ t i, (part (F t) i).card ≤ 2)
    (h : 2*S.card ≤ ∑ j, hits S F i j) (t : Ix p) (ht : t ∈ S) :
    (part (F t) i).card = 2 := by
  rw [total, mul_comm, ← smul_eq_mul, ← sum_const] at h
  have le (u) (_ : u ∈ S) := bound u i
  exact (sum_eq_sum_iff_of_le le).mp (le_antisymm (sum_le_sum le) h) t ht

theorem upper (S : Finset (Ix p)) (F : Ix p → Ix p → ℤ) (i : Ix p)
    (bound : ∀ t i, (part (F t) i).card ≤ 2) :
    (∑ j, hits S F i j) ≤ 2*S.card := by
  rw [total,mul_comm,← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun t _ => bound t i

theorem u_hits (hp : p.Prime) {i j : Ix p} {a : ℕ} (ha : a < 2)
    (hx : (p:ℤ)^a ∣ x j-x i) (nx : ¬ (p:ℤ)^(a+1) ∣ x j-x i)
    (hy : (p:ℤ)^a ∣ z j-z i) (ny : ¬ (p:ℤ)^(a+1) ∣ z j-z i) :
    hits (Shear.units p 2) (U z) i j = p^a := by
  have eq : ((Shear.units p 2).filter fun t => U z t j = U z t i) =
      (univ.filter fun t : Ix p => x j-x i ≡ x t*(z j-z i) [ZMOD (p^2:ℕ)]) := by
    ext t
    simp only [mem_filter, Shear.units,mem_univ,true_and,u_iff,Nat.cast_pow]
    refine ⟨And.right, fun e => ⟨?_,e⟩⟩
    intro ht
    apply nx
    apply (e.of_dvd (pow_dvd_pow _ ha)).dvd_iff.mpr
    rw [pow_succ']
    exact mul_dvd_mul ht hy
  rw [hits,eq,card_filter]
  change Shear.hits (p^2) (x j-x i) (z j-z i) = _
  rw [Shear.hits_eq (Nat.pow_pos hp.pos),Shear.gcd_at hp ha hy ny, Nat.cast_pow, ite_eq_left hx]

theorem v_hits (hp : p.Prime) {i j : Ix p} {a : ℕ} (ha : a < 2)
    (hx : (p:ℤ)^a ∣ x j-x i) (nx : ¬ (p:ℤ)^(a+1) ∣ x j-x i)
    (hy : (p:ℤ)^(a+1) ∣ z j-z i) :
    hits univ (V z) i j = p^a := by
  rw [pow_succ'] at hy
  obtain ⟨r,er⟩ := hy
  have e (t : Ix p) : V z t j = V z t i ↔ (p:ℤ)^a*r ≡ x t*(x j-x i) [ZMOD (p^2:ℕ)] := by
    rw [v_iff,er,Nat.cast_pow,pow_succ' (p:ℤ) 2,mul_assoc,mul_assoc]
    exact ⟨Int.ModEq.mul_left_cancel' (Int.natCast_ne_zero.mpr hp.ne_zero),
      fun h => h.mul_left'⟩
  rw [hits,card_filter]
  simp_rw [e]
  change Shear.hits (p^2) ((p:ℤ)^a*r) (x j-x i) = _
  rw [Shear.hits_eq (Nat.pow_pos hp.pos),Shear.gcd_at hp ha hx nx, Nat.cast_pow,
    ite_eq_left (dvd_mul_right _ _)]

theorem external (hp : p.Prime) {i j : Ix p}
    (hc : col j ≠ col i) (hg : grp z j = grp z i) : hits univ (V z) i j = 1 := by
  rw [ne_eq,col_iff] at hc
  rw [grp_iff] at hg
  simpa using v_hits (z:=z) hp (i:=i) (j:=j) (a:=0) (by decide)
    (by simp) (by simpa using hc) (by simpa using hg)

theorem internal (hp : p.Prime) {i j : Ix p} (ne : i ≠ j)
    (hh : cell z j = cell z i) : hits univ (V z) i j = p := by
  obtain ⟨hc,hy⟩ := (cell_iff z i j).mp hh
  simpa using v_hits (z:=z) hp (i:=i) (j:=j) (a:=1) (by decide)
    (by simpa using (col_iff i j).mp hc)
    (fun h => ne (x_unique i j h)) hy

theorem u_lower (hp : p.Prime) (hz : Graph z) (i : Ix p) :
    (Shear.units p 2).card + p^2 + p*p ≤
      (∑ j, hits (Shear.units p 2) (U z) i j) + (part (grp z) i).card +
        p * (part (cell z) i).card := by
  have one (j : Ix p) (_ : j ∈ univ) :
      (if j=i then (Shear.units p 2).card else 0) + 1 +
        p*(if col j = col i then 1 else 0) ≤
      hits (Shear.units p 2) (U z) i j + (if grp z j = grp z i then 1 else 0) +
        p*(if cell z j = cell z i then 1 else 0) := by
    by_cases ne : j = i
    · subst j; simp
    by_cases hc : col j = col i
    · have hg := hz.respects i j hc
      by_cases hh : cell z j = cell z i
      · simp [ne,hc,hg,hh]
      have h := u_hits hp (i:=i) (j:=j) (z:=z) (a:=1) (by decide)
        (by simpa using (col_iff i j).mp hc)
        (fun h => ne (x_unique i j h).symm)
        (by simpa using (grp_iff z i j).mp hg) (fun d => hh ((cell_iff z i j).mpr ⟨hc,d⟩))
      simp [ne,hc,hg,hh,h,add_comm]
    · by_cases hg : grp z j = grp z i
      · simp [ne,hc,hg]; omega
      have h := u_hits hp (i:=i) (j:=j) (z:=z) (a:=0) (by decide)
        (by simp) (by simpa using mt (col_iff i j).mpr hc)
        (by simp) (by simpa using mt (grp_iff z i j).mpr hg)
      simp [ne,hc,h]; omega
  have sum := sum_le_sum one
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    ← card_filter,← card_filter,← card_filter] at sum
  simp only [sum_ite_eq',mem_univ,↓reduceIte,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul,mul_one] at sum
  have c := col_size hp i
  unfold part at c
  rw [c] at sum
  exact sum

theorem v_lower (hp : p.Prime) (i : Ix p) :
    p^2 + (part (grp z) i).card + p * (part (cell z) i).card ≤
      (∑ j, hits univ (V z) i j) + p + p := by
  have one (j : Ix p) (_ : j ∈ univ) :
      (if j=i then p^2 else 0) + (if grp z j = grp z i then 1 else 0) +
        p*(if cell z j = cell z i then 1 else 0) ≤
      hits univ (V z) i j + (if col j = col i then 1 else 0) +
        (if j=i then p else 0) := by
    by_cases ne : j = i
    · subst j; simp
    by_cases hc : col j = col i
    · by_cases hh : cell z j = cell z i
      · have h := internal hp (Ne.symm ne) hh
        simp only [ne,hc,h,hh,↓reduceIte,mul_one]; split <;> omega
      simp only [ne,hc,hh,↓reduceIte,mul_zero]; split <;> omega
    · have hh : cell z j ≠ cell z i := fun e => hc ((cell_iff z i j).mp e).1
      by_cases hg : grp z j = grp z i
      · simp [ne,hc,hh,hg,external hp hc hg]
      simp [ne,hg,hh]
  have sum := sum_le_sum one
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,
    ← card_filter,← card_filter,← card_filter] at sum
  have c := col_size hp i
  unfold part at c
  simp only [c,sum_ite_eq',mem_univ,↓reduceIte] at sum
  exact sum

def Sat (z : Ix p → ℤ) (i : Ix p) : Prop :=
  (part (grp z) i).card + p * (part (cell z) i).card = p^2 + p + p

theorem limit (hp : p.Prime) (hz : Graph z) (i : Ix p) :
    (part (grp z) i).card + p * (part (cell z) i).card ≤ p^2 + p + p := by
  have a := v_lower (z:=z) hp i
  have b := upper univ (V z) i (v_bound hz)
  rw [card_univ,Fintype.card_fin] at b
  omega

theorem paired (hp : p.Prime) (hz : Graph z) {i : Ix p} (hi : Sat z i) (t : Ix p) :
    (part (V z t) i).card = 2 := by
  apply full (S:=univ) (v_bound hz) _ t (mem_univ t)
  rw [card_univ,Fintype.card_fin]
  unfold Sat at hi
  have a := v_lower (z:=z) hp i
  omega

theorem other_paired (hp : p.Prime) (hz : Graph z) {i : Ix p} (hi : ¬Sat z i)
    (t : Ix p) (ht : t ∈ Shear.units p 2) : (part (U z t) i).card = 2 := by
  apply full (u_bound hz) _ t ht
  have a := u_lower hp hz i
  have lt := lt_of_le_of_ne (limit hp hz i) hi
  obtain ⟨k,hk⟩ := grp_size hp hz i
  rw [hk,← mul_add] at lt
  conv at lt => rhs; rw [sq,← Nat.mul_succ,← Nat.mul_succ]
  have le := Nat.mul_le_mul_left p (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left lt))
  rw [mul_add,Nat.mul_succ] at le
  have c := (Shear.sizes hp (show 0 < 2 by decide)).1
  rw [show 2-1=1 by decide,pow_one] at c
  have := sq p
  omega

/-- A fixed unit direction cannot pair off the odd number of points. -/
theorem exists_sat (hp : p.Prime) (ho : 2 < p) (hz : Graph z) : ∃ i, Sat z i := by
  by_contra! h
  have c := (Shear.sizes hp (show 0 < 2 by decide)).1
  rw [show 2-1=1 by decide,pow_one] at c
  have := sq p
  have hlt : p < p*p := by simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (Shear.units p 2).card by omega)
  have he : 2 ∣ (univ : Finset (Ix p)).card := by
    apply partition_dvd (U z t) (fun _ _ => subset_univ _)
    intro i _
    rw [other_paired hp hz (h i) t ht]
  rw [card_univ,Fintype.card_fin] at he
  exact Nat.not_even_iff_odd.mpr (hp.odd_of_ne_two ho.ne').pow (even_iff_two_dvd.mpr he)

end Torus.Square
