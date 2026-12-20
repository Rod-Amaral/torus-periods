import TorusSqCount

/-! Project directions modulo p. An occupied cell on a projected line can
have at most p points of the line outside its own column. -/
namespace Torus.Square
open Finset
variable {p : ℕ} {z : Ix p → ℤ} {s t i j : Ix p}

def inner (z : Ix p → ℤ) (t i : Ix p) := (col i, V z t i)

theorem v_to_w (h : V z s j = V z s i) : W z s j = W z s i :=
  (w_iff _ _ _ _).mpr (((v_iff _ _ _ _).mp h).of_dvd (pow_dvd_pow _ (by decide)))

theorem w_to_grp (h : W z t j = W z t i) : grp z j = grp z i := by
  rw [grp_iff]
  apply (((w_iff _ _ _ _).mp h).of_dvd (dvd_pow_self _ (by decide))).dvd_iff.mpr
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

theorem col_w (hc : col j = col i) : W z t j = W z t i ↔ cell z j = cell z i := by
  rw [cell_iff,w_iff, and_iff_right hc]
  have d : (p:ℤ)^2 ∣ p*x t*(x j-x i) := by
    rw [sq,mul_assoc]
    exact mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_right ((col_iff _ _).mp hc) _)
  rw [Int.modEq_iff_dvd]
  exact ⟨fun h => (dvd_sub_right d).mp h,fun h => dvd_sub d h⟩

theorem same_v (hc : col j = col i) (h : col s = col t) :
    V z s j = V z s i ↔ V z t j = V z t i := by
  rw [v_iff,v_iff]
  have e : (p:ℤ)*x t*(x j-x i) ≡ p*x s*(x j-x i) [ZMOD (p:ℤ)^3] := by
    rw [Int.modEq_iff_dvd,← sub_mul,← mul_sub,pow_succ,sq]
    exact mul_dvd_mul (mul_dvd_mul (dvd_refl _) ((col_iff t s).mp h)) ((col_iff i j).mp hc)
  exact ⟨fun r => r.trans e.symm,fun r => r.trans e⟩

theorem same_w (hp : p.Prime) (hc : col j ≠ col i) (hv : V z s j = V z s i) :
    W z t j = W z t i ↔ col s = col t := by
  have hw := (w_iff _ _ _ _).mp (v_to_w hv)
  rw [w_iff]
  have e : (z j-z i ≡ p*x t*(x j-x i) [ZMOD (p:ℤ)^2]) ↔
      (p:ℤ)*x t*(x j-x i) ≡ p*x s*(x j-x i) [ZMOD (p:ℤ)^2] :=
    ⟨fun h => h.symm.trans hw,fun h => hw.trans h.symm⟩
  rw [e,Int.modEq_iff_dvd,← sub_mul,← mul_sub,sq,mul_assoc,
    Int.mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hp.ne_zero),col_iff]
  exact ⟨fun d => ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd d).resolve_right
    (mt (col_iff _ _).mpr hc),fun d => dvd_mul_of_dvd_left d _⟩

theorem counted (hp : p.Prime) (z : Ix p → ℤ) (t i j : Ix p) :
    hits (part col t) (V z) i j + (if cell z j = cell z i then 1 else 0) =
      (if W z t j = W z t i then 1 else 0) +
      p*(if inner z t j = inner z t i then 1 else 0) := by
  by_cases hc : col j = col i
  · have eq : ((part col t).filter fun s => V z s j = V z s i) =
        ((part col t).filter fun _ => V z t j = V z t i) := by
      ext s
      simp only [mem_filter,mem_part]
      exact and_congr_right (fun h => same_v hc h)
    rw [hits,eq]
    simp only [col_w hc]
    by_cases h : V z t j = V z t i <;> simp [h,inner,hc,col_size hp,add_comm]
  · have nh : cell z j ≠ cell z i := fun e => hc ((cell_iff _ _ _).mp e).1
    have ni : inner z t j ≠ inner z t i := fun e => hc (congrArg Prod.fst e)
    simp only [nh,ni,↓reduceIte,mul_zero,add_zero]
    by_cases h : W z t j = W z t i
    · have eq : ((part col t).filter fun s => V z s j = V z s i) =
          (univ.filter fun s => V z s j = V z s i) := by
        ext s
        simp only [mem_filter,mem_univ,true_and,mem_part]
        exact ⟨And.right, fun hv => ⟨(same_w hp hc hv).mp h,hv⟩⟩
      rw [hits,eq,ite_eq_left h]
      exact external hp hc (w_to_grp h)
    · rw [hits,ite_eq_right h, card_eq_zero,filter_eq_empty_iff]
      intro s hs hv
      exact h ((same_w hp hc hv).mpr (mem_part.mp hs))

theorem projected (hp : p.Prime) (z : Ix p → ℤ) (t i : Ix p) :
    (∑ s ∈ part col t, (part (V z s) i).card) + (part (cell z) i).card =
      (part (W z t) i).card + p * (part (inner z t) i).card := by
  have eq := sum_congr (rfl : (univ : Finset (Ix p)) = univ) (fun j _ => counted hp z t i j)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← card_filter,← card_filter,
    ← card_filter,total] at eq
  exact eq

theorem cell_sub (z : Ix p → ℤ) (t i : Ix p) : part (cell z) i ⊆ part (W z t) i := by
  intro j hj
  have e := mem_part.mp hj
  exact mem_part.mpr ((col_w ((cell_iff _ _ _).mp e).1).mpr e)

theorem line_ineq (hp : p.Prime) (hz : Graph z) (t i : Ix p) :
    (part (W z t) i).card + p * (part (inner z t) i).card ≤
    2*p + (part (cell z) i).card := by
  rw [← projected hp]
  have e := upper (part col t) (V z) i (v_bound hz)
  rw [total,col_size hp] at e
  exact Nat.add_le_add_right e _

theorem line_bound (hp : p.Prime) (hz : Graph z) (t i : Ix p) :
    (part (W z t) i).card ≤ p + (part (cell z) i).card := by
  have h := line_ineq hp hz t i
  have pos : 1 ≤ (part (inner z t) i).card := card_pos.mpr ⟨i,mem_part.mpr rfl⟩
  have := Nat.le_mul_of_pos_right p pos
  omega

theorem isolated (hp : p.Prime) (hz : Graph z)
    (ne : i ≠ j) (hc : col j = col i) (h : V z t j = V z t i) :
    part (W z t) i = part (cell z) i := by
  have c := line_ineq hp hz t i
  have h2 : 1 < (part (inner z t) i).card :=
    one_lt_card.mpr ⟨i,mem_part.mpr rfl, j,mem_part.mpr (Prod.ext hc h),ne⟩
  have := Nat.mul_le_mul_left p (show 2 ≤ _ from h2)
  rw [mul_comm p 2] at this
  exact (eq_of_subset_of_card_le (cell_sub z t i) (by omega)).symm

theorem out_line (hp : p.Prime) (hz : Graph z) (hi : Sat z i) (hc : col j ≠ col i)
    (hw : W z t j = W z t i) :
    (part (W z t) i).card = p + (part (cell z) i).card := by
  have c : (part (inner z t) i).card ≤ 1 := by
    by_contra! h
    obtain ⟨k,hk,ne⟩ := exists_mem_ne h i
    have e := mem_part.mp hk
    have eq := isolated hp hz (Ne.symm ne) (congrArg Prod.fst e) (congrArg Prod.snd e)
    have h' : j ∈ part (W z t) i := mem_part.mpr hw
    rw [eq,mem_part,cell_iff] at h'
    exact hc h'.1
  have h := projected hp z t i
  simp_rw [paired hp hz hi] at h
  rw [sum_const,smul_eq_mul,col_size hp,mul_comm p 2] at h
  have hc' := Nat.mul_le_mul_left p c
  rw [mul_one] at hc'
  have := line_bound hp hz t i
  omega

theorem transfer (hp : p.Prime) (hz : Graph z) (hi : Sat z i)
    (hc : col j ≠ col i) (hg : grp z j = grp z i) : Sat z j := by
  have he := external hp hc hg
  unfold hits at he
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (univ.filter fun t => V z t j = V z t i).card
    from Nat.lt_of_lt_of_eq (by decide) he.symm)
  have w := v_to_w (mem_filter.mp ht).2
  have b := line_bound hp hz t j
  rw [same w,out_line hp hz hi hc w] at b
  apply le_antisymm (limit hp hz j)
  rw [same hg,← show _ = p^2 + p + p from hi]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_of_add_le_add_left b)) _

theorem many (hp : p.Prime) (hi : Sat z i) :
    1 < (part (cell z) i).card ∧ p < (part (grp z) i).card := by
  have c : part (cell z) i ⊆ part col i :=
    fun _ hj => mem_part.mpr ((cell_iff _ _ _).mp (mem_part.mp hj)).1
  have sc := card_le_card c
  rw [col_size hp] at sc
  have sg := card_le_univ (part (grp z) i)
  rw [Fintype.card_fin] at sg
  unfold Sat at hi
  have h := hp.pos
  have mul := Nat.mul_le_mul_left p sc
  have eq := sq p
  refine ⟨?_,by omega⟩
  by_contra! hle
  have := Nat.mul_le_mul_left p hle
  rw [mul_one] at this
  omega

theorem sat_even (hp : p.Prime) (hz : Graph z) (hi : Sat z i) :
    2 ∣ (part (cell z) i).card := by
  obtain ⟨j,hj,ne⟩ := exists_mem_ne (many hp hi).1 i
  have hh := mem_part.mp hj
  have e := internal hp (Ne.symm ne) hh
  unfold hits at e
  obtain ⟨t,ht⟩ := card_pos.mp (Nat.lt_of_lt_of_eq hp.pos e.symm)
  have he := isolated hp hz (Ne.symm ne) ((cell_iff _ _ _).mp hh).1 (mem_filter.mp ht).2
  apply partition_dvd (V z t)
  · intro a ha b hb
    rw [← he,mem_part] at ha ⊢
    exact (v_to_w (mem_part.mp hb)).trans ha
  · intro a ha
    have e' := mem_part.mp ha
    have hg := hz.respects i a ((cell_iff _ _ _).mp e').1
    have h' : Sat z a := by
      unfold Sat
      rw [same hg,same e']
      exact hi
    rw [paired hp hz h']

/-- The other column in the group would have even size. -/
theorem impossible (hp : p.Prime) (ho : 2 < p) (hz : Graph z) : False := by
  obtain ⟨a,hs⟩ := exists_sat hp ho hz
  have ex : ∃ j ∈ part (grp z) a, col j ≠ col a := by
    by_contra! h
    have le := card_le_card (show part (grp z) a ⊆ part col a from
      fun j hj => mem_part.mpr (h j hj))
    rw [col_size hp] at le
    exact (many hp hs).2.not_ge le
  obtain ⟨j,hj,hc⟩ := ex
  have even : 2 ∣ (part col j).card := by
    apply partition_dvd (cell z)
    · intro k hk r hr
      exact mem_part.mpr (((cell_iff z k r).mp (mem_part.mp hr)).1.trans (mem_part.mp hk))
    · intro k hk
      have e := mem_part.mp hk
      exact sat_even hp hz (transfer hp hz hs (fun q => hc (e.symm.trans q))
        ((hz.respects j k e).trans (mem_part.mp hj)))
  rw [col_size hp] at even
  exact Nat.not_even_iff_odd.mpr (hp.odd_of_ne_two ho.ne') (even_iff_two_dvd.mpr even)

theorem no_full (hp : p.Prime) (ho : 2 < p) : tau (p^2) (p^4) < 2*p^2 := by
  apply lt_of_le_of_ne (tau_bound _ _)
  intro e
  have h := tau_spec (Nat.pow_pos hp.pos (n:=2)) (Nat.pow_pos hp.pos (n:=4))
  rw [e] at h
  obtain ⟨f,hf⟩ := h
  obtain ⟨z,hz⟩ := transversal hp hf
  exact impossible hp ho hz

#print axioms no_full

end Torus.Square
