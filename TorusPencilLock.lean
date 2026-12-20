import TorusPencilCritical

/-! A quiet branch uses an entire class one digit later. -/
namespace Torus.Pencil
open Finset Torus.Tree
variable {p a d : ℕ} [Fact p.Prime] {z : ℕ → ℤ}

theorem shift_wt (a d : ℕ) (r : ZMod p) (x y : ℤ) :
    wt a (d+1) r x (p*y) = wt a d r x y := by
  unfold wt
  apply sum_congr rfl
  intro j _
  have hn := Int.natCast_ne_zero.mpr (prime p).ne_zero
  have he : matchAt p (d+1) j r x (p*y) ↔ matchAt p d j r x y := by
    unfold matchAt
    rw [pow_succ' _ d,mul_assoc (p:ℤ) (p^d) (r.val:ℤ),mul_assoc (p:ℤ) (p^d*r.val) x,← Nat.add_assoc,pow_succ' _ (j+1+d)]
    exact ⟨Int.ModEq.mul_left_cancel' hn,fun h => h.mul_left'⟩
  simp only [he]

theorem shift_load (hz : Lip p z) (q : Quiet p a z) (d : ℕ) (r : ZMod p)
    {x : ℕ} (hx : x < p^a) :
    load a (d+1) r z x = load a d r (Torus.Tree.cut p a z) x := by
  unfold load
  apply sum_congr rfl
  intro y hy
  rw [cut_diff hz q hx (mem_range.mp hy),shift_wt]

theorem isolate (ho : 2 < p) (h : Critical p (a+3) z) {i : ZMod p}
    (q : Quiet p (a+2) (child z i)) {r : ZMod p} (hr : r ≠ 0) :
    ∃ x < p^(a+2), cross (a+2) 1 r z i x = 0 := by
  obtain ⟨x,hx,hf⟩ := fill ho (reduce h i q) hr
  have le := load_any (d:=1) h.free (put_lt i hx) hr
  rw [load_step h.lip,shift_load (Lip.sub h.lip i) q 0 r hx] at le
  unfold nextGraph at hf
  rw [hf,pow_succ' p (a+1)] at le
  exact ⟨x,hx,by omega⟩

theorem no_match {i l r : ZMod p} {x y : ℕ} (li : l ≠ i) (hy : y < p^a)
    (zero : cross a d r z i x = 0) :
    ¬ matchAt p d 0 r ((put l y:ℤ)-put i x) (z (put l y)-z (put i x)) := by
  intro e
  unfold cross at zero
  have out := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp zero l (mem_univ _)
  have no := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp out y (mem_range.mpr hy)
  rw [ite_eq_left ⟨li,e⟩] at no
  contradiction

theorem first_match (hz : Lip p z) {i l r : ZMod p} {x y : ℕ}
    (same : root p z l = root p z i)
    (s : (child z l y : ZMod p) - child z i x = r*(l-i)) :
    matchAt p 1 0 r ((put l y:ℤ)-put i x) (z (put l y)-z (put i x)) := by
  rw [matchAt,pow_one,digit_div hz l,digit_div hz i,same,add_sub_add_left_eq_sub,
    ← mul_sub,mul_assoc,sq]
  apply Int.ModEq.mul_left'
  rw [← ZMod.intCast_eq_intCast_iff]
  simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,
    ZMod.natCast_zmod_val] using s

/-- Two first digits with the same output cannot separate at the next
digit if the first branch uses no unit slope. -/
theorem first_lock (ho : 2 < p) (h : Critical p (a+3) z) {i l : ZMod p}
    (q : Quiet p (a+2) (child z i)) (same : root p z l = root p z i)
    {x y : ℕ} (hx : x < p^(a+2)) (hy : y < p^(a+2)) :
    (child z l y : ZMod p) = child z i x := by
  have fixed (v : ℕ) (hv : v < p^(a+2)) : (child z i v : ZMod p) = child z i x := by
    rw [ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd]
    simpa using Quiet.deep (Lip.sub h.lip i) q hv hx (k:=0) (by simp)
  by_cases li : l = i
  · subst l
    exact fixed y hy
  by_contra ne
  let r : ZMod p := ((child z l y : ZMod p) - child z i x)/(l-i)
  have nr : r ≠ 0 := div_ne_zero (sub_ne_zero.mpr ne) (sub_ne_zero.mpr li)
  obtain ⟨v,hv,zero⟩ := isolate ho h q nr
  apply no_match li hy zero
  apply first_match h.lip same
  rw [fixed v hv]
  exact (div_mul_cancel₀ _ (sub_ne_zero.mpr li)).symm

#print axioms first_lock
end Torus.Pencil
