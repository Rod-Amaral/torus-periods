import TorusPivot

/-! The kernel size is the product of the successive gcd pivots. -/
namespace Torus.Pivot

variable {k d : ℕ}

private theorem mod_count {g t : ℕ} (ht : 0 < t) (v : ℤ) :
    (∑ i : Fin (g*t), if (i.val:ℤ) ≡ v [ZMOD t] then (1:ℕ) else 0) = g := by
  let r := Relations.red ht v
  have eq (a : Fin g) (b : Fin t) :
      ((↑(finProdFinEquiv (a,b)).val : ℤ) ≡ v [ZMOD t]) ↔ b = r := by
    have e : (↑(finProdFinEquiv (a,b)).val : ℤ) ≡ (b.val:ℤ) [ZMOD t] := by
      rw [Int.natCast_modEq_iff,finProdFinEquiv_apply_val,Nat.add_comm]
      exact Nat.ModEq.modulus_mul_add
    have er : (r.val : ℤ) ≡ v [ZMOD t] := Relations.red_eq ht v
    exact ⟨fun h => Fin.ext ((Int.natCast_modEq_iff.mp
      (e.symm.trans (h.trans er.symm))).eq_of_lt_of_lt b.isLt r.isLt),
      fun h => e.trans (h.symm ▸ er)⟩
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp_rw [eq]
  simp

theorem pivot_count (hd : 0 < d) {g : ℤ} (hg : 0 < g) (gd : g ∣ (d:ℤ)) {c : ℤ}
    (hc : g ∣ c) :
    (∑ i : Fin d, if (d:ℤ) ∣ g * i.val + c then (1:ℕ) else 0) = g.toNat := by
  obtain ⟨v,rfl⟩ := hc
  have h : g.toNat ∣ d := Int.ofNat_dvd.mp (by simpa [Int.toNat_of_nonneg hg.le] using gd)
  obtain ⟨t,rfl⟩ := h
  have ht := Nat.pos_of_mul_pos_left hd
  have eq (i : Fin (g.toNat*t)) :
      ((↑(g.toNat*t):ℤ) ∣ g*i.val+g*v) ↔ (i.val:ℤ) ≡ -v [ZMOD t] := by
    rw [Nat.cast_mul,Int.toNat_of_nonneg hg.le,← mul_add,Int.mul_dvd_mul_iff_left hg.ne',
      Int.modEq_iff_dvd,show -v-(i.val:ℤ) = -((i.val:ℤ)+v) by ring,dvd_neg]
  simp_rw [eq]
  exact mod_count ht _

/-- Arithmetic evaluation with no enumeration of vectors. -/
def kernel (d : ℕ) : {k : ℕ} → List (Row k) → ℕ
  | 0, _ => 1
  | k+1, fs => (leading (pivot d fs)).toNat * kernel d (k:=k) (reduce d fs)

def liftVec (z : Fin k → Fin d) : Fin k → ℤ := fun i => (z i).val

private theorem lift_cons (i : Fin d) (z : Fin k → Fin d) :
    liftVec (Fin.cons (α := fun _ => Fin d) i z) = vec i.val (liftVec z) := by
  funext j
  cases j using Fin.cases <;> simp [liftVec,vec]

private theorem fiber_count (hd : 0 < d) (fs : List (Row (k+1))) (z : Fin k → ℤ) :
    (∑ i : Fin d, if Solves d fs (vec i.val z) then (1:ℕ) else 0) =
      (leading (pivot d fs)).toNat * (if Solves d (reduce d fs) z then 1 else 0) := by
  simp_rw [solve_step hd]
  split
  next h =>
    simp only [h,true_and,mul_one]
    obtain ⟨hg,gd,_⟩ := pivot_spec hd fs
    apply pivot_count hd hg gd
    have hdv : (d:ℤ) ∣ ((d:ℤ) / leading (pivot d fs)) * tail (pivot d fs) z :=
      h _ List.mem_cons_self
    let g := leading (pivot d fs)
    have e : (d:ℤ) / g * g = d := Int.ediv_mul_cancel gd
    have ne : (d:ℤ) / g ≠ 0 := left_ne_zero_of_mul (show (d:ℤ) / g * g ≠ 0 by
      rw [e]; exact Int.natCast_ne_zero.mpr hd.ne')
    exact Int.dvd_of_mul_dvd_mul_left ne (by rw [e]; exact hdv)
  next h => simp [h]

theorem kernel_eq (hd : 0 < d) (fs : List (Row k)) :
    kernel d fs = ∑ z : Fin k → Fin d, if Solves d fs (liftVec z) then 1 else 0 := by
  induction k with
  | zero =>
    rw [kernel,Fintype.sum_unique]
    have h : Solves d fs (liftVec (d:=d) default) := by
      intro f _
      have e : liftVec (k:=0) (d:=d) default = 0 := by funext i; exact i.elim0
      rw [e,map_zero]
      exact dvd_zero _
    simp only [h, ↓reduceIte]
  | succ k ih =>
    rw [kernel,ih,Finset.mul_sum,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => Fin d)),
      Fintype.sum_prod_type,Finset.sum_comm (s := Finset.univ (α := Fin d))]
    apply Finset.sum_congr rfl
    intro z _
    simp only [Fin.consEquiv_apply,lift_cons]
    exact (fiber_count hd fs (liftVec z)).symm

#print axioms kernel_eq
end Torus.Pivot
