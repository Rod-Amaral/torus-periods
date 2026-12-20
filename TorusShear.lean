import TorusKernel

/-!
# Rigidity at two points per row

All shears x - t y must put exactly two points above every residue.
Sum this identity over t. A target shifted by a multiple of p^j only
changes the summands from points agreeing in y modulo p^(j+1).
This lets us prescribe the next digit of x while keeping y close.
-/
namespace Torus.Shear

variable {p a d n : ℕ}

def hits (d : ℕ) (x y : ℤ) : ℕ :=
  ∑ t : Fin d, if x ≡ (t.val:ℤ)*y [ZMOD d] then 1 else 0

theorem hits_eq (hd : 0 < d) (x y : ℤ) :
    hits d x y = if (↑(y.gcd d) : ℤ) ∣ x then y.gcd d else 0 := by
  let g : ℤ := y.gcd d
  have gd : g ∣ (d:ℤ) := Int.gcd_dvd_right _ _
  have gy : g ∣ y := Int.gcd_dvd_left _ _
  have gp : 0 < g := Int.natCast_pos.mpr
    (Int.gcd_pos_of_ne_zero_right _ (Int.natCast_ne_zero.mpr hd.ne'))
  rw [hits]
  split
  next hx =>
    obtain ⟨v,hv⟩ := hx
    let u := y.gcdA d * v
    have hu : x ≡ u*y [ZMOD d] := by
      rw [hv,Int.gcd_eq_gcd_ab,Int.modEq_iff_dvd]
      exact ⟨-(y.gcdB d*v),by unfold u; ring⟩
    have iff (t : Fin d) : x ≡ (t.val:ℤ)*y [ZMOD d] ↔ (d:ℤ) ∣ g*t.val + g*(-u) := by
      rw [show g*t.val + g*(-u) = ((t.val:ℤ)-u)*g by ring]
      have h : x ≡ (t.val:ℤ)*y [ZMOD d] ↔ (d:ℤ) ∣ ((t.val:ℤ)-u)*y := by
        rw [sub_mul,← Int.modEq_iff_dvd]
        exact ⟨fun e => hu.symm.trans e,fun e => hu.trans e⟩
      rw [h]
      constructor
      · intro w
        unfold g
        rw [Int.gcd_eq_gcd_ab,mul_add,← mul_assoc,← mul_assoc]
        exact dvd_add (dvd_mul_of_dvd_left w _)
          (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
      · intro w
        exact w.trans (mul_dvd_mul_left _ gy)
    simp_rw [iff]
    exact (Pivot.pivot_count hd gp gd (dvd_mul_right g (-u))).trans (Int.toNat_natCast _)
  next hx =>
    apply Finset.sum_eq_zero
    intro t _
    split
    next ht => exact (hx ((ht.of_dvd gd).dvd_iff.mpr (dvd_mul_of_dvd_right gy _))).elim
    · rfl

theorem hits_self (hd : 0 < d) (x : ℤ) : hits d x 0 = if (d:ℤ) ∣ x then d else 0 := by
  simp [hits_eq hd]

theorem gcd_at {j : ℕ} (hp : p.Prime) (hj : j < a) {x : ℤ}
    (hx : (p:ℤ)^j ∣ x) (hn : ¬(p:ℤ)^(j+1) ∣ x) :
    x.gcd (p^a : ℕ) = p^j := by
  have d := Int.ofNat_dvd.mp (Int.gcd_dvd_right x (p^a : ℕ))
  obtain ⟨i,_,e⟩ := (Nat.dvd_prime_pow hp).mp d
  apply Nat.dvd_antisymm
  · rw [e]
    apply pow_dvd_pow
    by_contra! h
    apply hn
    rw [← Nat.cast_pow]
    exact (Int.ofNat_dvd.mpr ((pow_dvd_pow _ h : p^(j+1) ∣ p^i).trans (dvd_of_eq e.symm))).trans
      (Int.gcd_dvd_left _ _)
  · exact Int.dvd_gcd (by simpa using hx) (Int.ofNat_dvd.mpr (pow_dvd_pow _ hj.le))

private theorem two (hd : 0 < d) (f : Fin (2*d) → Point) (cap : Cap d n f)
    (t y c : ℤ) :
    (∑ i, if (f i).1-c ≡ t*((f i).2-y) [ZMOD d] then 1 else 0) = (2:ℕ) := by
  let row (i : Fin (2*d)) := Relations.red hd ((f i).1 - t*((f i).2-y))
  have eq (i j) (h : row i = row j) : (f j).1-(f i).1 ≡ ((f j).2-(f i).2)*t [ZMOD d] := by
    have ei : (row i).val ≡ (f i).1 - t*((f i).2-y) [ZMOD (d:ℤ)] := Relations.red_eq hd _
    have ej : (row j).val ≡ (f j).1 - t*((f j).2-y) [ZMOD (d:ℤ)] := Relations.red_eq hd _
    rw [h] at ei
    apply Int.modEq_iff_dvd.mpr
    convert Int.modEq_iff_dvd.mp (ej.symm.trans ei) using 1
    ring
  let fiber (u : Fin d) := Finset.univ.filter fun i => row i = u
  have le (u) (_ : u ∈ Finset.univ) : (fiber u).card ≤ 2 := by
    by_contra! h
    obtain ⟨i,hi,j,hj,l,hl,ij,il,jl⟩ := Finset.two_lt_card.mp h
    simp only [fiber,Finset.mem_filter] at hi hj hl
    exact cap i j l ij il jl ⟨(f j).2-(f i).2,(f l).2-(f i).2,t,1,
      eq i j (hi.2.trans hj.2.symm),by simp,eq i l (hi.2.trans hl.2.symm),by simp⟩
  have total : ∑ u, (fiber u).card = ∑ _u : Fin d, 2 := by
    have h := Finset.sum_fiberwise Finset.univ row (fun _ => (1:ℕ))
    simp only [Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,Fintype.card_fin] at h
    simpa [fiber,mul_comm] using h
  have exact2 := (Finset.sum_eq_sum_iff_of_le le).mp total (Relations.red hd c) (Finset.mem_univ _)
  refine Eq.trans ?_ exact2
  unfold fiber
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  have h : (f i).1-c ≡ t*((f i).2-y) [ZMOD d] ↔ row i = Relations.red hd c := by
    have e : (row i).val ≡ (f i).1-t*((f i).2-y) [ZMOD (d:ℤ)] := Relations.red_eq hd _
    have e' := Relations.red_eq hd c
    have he : (f i).1-c ≡ t*((f i).2-y) [ZMOD d] ↔
        (f i).1-t*((f i).2-y) ≡ c [ZMOD d] := by
      rw [Int.modEq_iff_dvd,Int.modEq_iff_dvd]
      rw [show t*((f i).2-y)-((f i).1-c) = c-((f i).1-t*((f i).2-y)) by ring]
    rw [he]
    exact ⟨fun q => Fin.ext ((Int.natCast_modEq_iff.mp
      (e.trans (q.trans e'.symm))).eq_of_lt_of_lt (row i).isLt (Relations.red hd c).isLt),
      fun q => e.symm.trans (q.symm ▸ e')⟩
  simp only [h]

theorem mass (hd : 0 < d) (f : Fin (2*d) → Point) (cap : Cap d n f) (y c : ℤ) :
    (∑ i, hits d ((f i).1-c) ((f i).2-y)) = 2*d := by
  unfold hits
  rw [Finset.sum_comm]
  simp_rw [two hd f cap]
  simp [mul_comm]

variable {f : Fin (2*p^a) → Point}

/-- Shift the prescribed x by p^j. The lost contribution of the centre
has to be made up by a point in the new residue class at level j+1. -/
theorem next_digit (hp : p.Prime) (cap : Cap (p^a) n f)
    (u : Fin (2*p^a)) (x : ℤ) {j : ℕ} (hj : j < a)
    (hx : (p:ℤ)^j ∣ (f u).1 - x) :
    ∃ i, (p:ℤ)^(j+1) ∣ (f i).1-x ∧ (p:ℤ)^(j+1) ∣ (f i).2-(f u).2 := by
  by_contra! h
  have hd : 0 < p^a := Nat.pow_pos hp.pos
  have less (i) (_ : i ∈ Finset.univ) :
      hits (p^a) ((f i).1-x) ((f i).2-(f u).2) ≤
      hits (p^a) ((f i).1-(f u).1) ((f i).2-(f u).2) := by
    rw [hits_eq hd,hits_eq hd]
    split
    next hi =>
      let y := (f i).2-(f u).2
      obtain ⟨e,_,he⟩ := (Nat.dvd_prime_pow hp).mp
        (Int.ofNat_dvd.mp (Int.gcd_dvd_right y (p^a : ℕ)))
      have le : e ≤ j := by
        by_contra! gt
        have d : (p:ℤ)^(j+1) ∣ ↑(y.gcd (p^a : ℕ)) := by
          rw [he, Nat.cast_pow]
          exact pow_dvd_pow _ gt
        exact h i (d.trans hi) (d.trans (Int.gcd_dvd_left _ _))
      have ht : (↑(y.gcd (p^a : ℕ)) : ℤ) ∣ (f u).1-x := by
        rw [he,Nat.cast_pow]
        exact (pow_dvd_pow _ le).trans hx
      have hh := dvd_sub hi ht
      rw [sub_sub_sub_cancel_right] at hh
      simp only [hh,↓reduceIte,le_refl]
    · exact Nat.zero_le _
  have lt : hits (p^a) ((f u).1-x) ((f u).2-(f u).2) <
      hits (p^a) ((f u).1-(f u).1) ((f u).2-(f u).2) := by
    have nd : ¬ (↑(p^a:ℕ):ℤ) ∣ (f u).1-x := by
      rw [Nat.cast_pow]
      exact fun q => h u ((pow_dvd_pow _ hj).trans q) (by simp)
    rw [sub_self,sub_self,hits_self hd,hits_self hd]
    simp only [nd,↓reduceIte,dvd_zero]
    exact hd
  have bad := Finset.sum_lt_sum less ⟨u,Finset.mem_univ _,lt⟩
  rw [mass hd f cap,mass hd f cap] at bad
  exact lt_irrefl _ bad

/-- At full size, a change in x at digit j can be matched while retaining
the first j+1 digits of y. All higher digits of x can be specified too. -/
theorem match_row (hp : p.Prime) (cap : Cap (p^a) n f)
    (u : Fin (2*p^a)) (x : ℤ) {j : ℕ} (hj : j < a)
    (hx : (p:ℤ)^j ∣ (f u).1 - x) :
    ∃ i, (p:ℤ)^a ∣ (f i).1-x ∧ (p:ℤ)^(j+1) ∣ (f i).2-(f u).2 := by
  suffices more : ∀ t, j+1 ≤ t → t ≤ a →
      ∃ i, (p:ℤ)^t ∣ (f i).1-x ∧ (p:ℤ)^(j+1) ∣ (f i).2-(f u).2 from more a hj le_rfl
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => next_digit hp cap u x hj hx
  | succ t ht ih =>
    intro hta
    obtain ⟨v,hv,hy⟩ := ih (by omega)
    obtain ⟨w,hw,hwy⟩ := next_digit hp cap v x hta hv
    refine ⟨w,hw,?_⟩
    simpa only [sub_add_sub_cancel] using
      dvd_add ((pow_dvd_pow (p:ℤ) (show j+1 ≤ t+1 by omega)).trans hwy) hy

#print axioms match_row
end Torus.Shear
