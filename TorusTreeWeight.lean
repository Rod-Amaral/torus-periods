import TorusTreeDigits

/-! Charges in a residue class of slopes. -/
namespace Torus.Tree
open Finset
variable {p a d j k x y : ℕ} {z : ℕ → ℤ}

def Exact (p j : ℕ) (X : ℤ) := (p:ℤ)^j ∣ X ∧ ¬(p:ℤ)^(j+1) ∣ X
instance (p j : ℕ) (X : ℤ) : Decidable (Exact p j X) := by unfold Exact; infer_instance

def matchAt (p d j : ℕ) (r : ZMod p) (X Z : ℤ) :=
  Z ≡ (p:ℤ)^d*r.val*X [ZMOD (p:ℤ)^(j+1+d)]
instance (p d j : ℕ) (r : ZMod p) (X Z : ℤ) : Decidable (matchAt p d j r X Z) := by
  unfold matchAt; infer_instance

def wt (a d : ℕ) (r : ZMod p) (X Z : ℤ) : ℕ :=
  ∑ j ∈ range a, if Exact p j X ∧ matchAt p d j r X Z then p^j else 0

def load (a d : ℕ) (r : ZMod p) (z : ℕ → ℤ) (x : ℕ) :=
  ∑ y ∈ range (p^a), wt a d r ((y:ℤ)-x) (z y-z x)

theorem exact_unique {X : ℤ} (hj : Exact p j X) (hk : Exact p k X) : j = k := by
  rcases lt_trichotomy j k with h|h|h
  · exact (hj.2 ((pow_dvd_pow _ h).trans hk.1)).elim
  · exact h
  · exact (hk.2 ((pow_dvd_pow _ h).trans hj.1)).elim

theorem wt_exact {X Z : ℤ} (r : ZMod p) (d : ℕ) (hj : j < a) (h : Exact p j X) :
    wt a d r X Z = if matchAt p d j r X Z then p^j else 0 := by
  rw [wt,sum_eq_single_of_mem j (mem_range.mpr hj)]
  · simp [h]
  intro k _ hne
  exact ite_eq_right fun e => hne (exact_unique e.1 h)

variable [Fact p.Prime]

theorem wt_step (a d : ℕ) (r : ZMod p) (X Z : ℤ) :
    wt (a+1) d r (p*X) (p*Z) = p * wt a d r X Z := by
  have hn := Int.natCast_ne_zero.mpr (prime p).ne_zero
  have no : ¬ Exact p 0 (p*X) := fun h => h.2 (by simp)
  unfold wt
  rw [sum_range_succ',ite_eq_right (fun h => no h.1),add_zero,mul_sum]
  apply sum_congr rfl
  intro j _
  have e : Exact p (j+1) (p*X) ↔ Exact p j X := by
    unfold Exact
    rw [pow_succ' _ (j+1),pow_succ' _ j,Int.mul_dvd_mul_iff_left hn,
      Int.mul_dvd_mul_iff_left hn]
  have h : matchAt p d (j+1) r (p*X) (p*Z) ↔ matchAt p d j r X Z := by
    unfold matchAt
    rw [show j+1+1+d=j+1+d+1 by omega,pow_succ' _ (j+1+d),
      mul_left_comm ((p:ℤ)^d*r.val) p X]
    exact ⟨Int.ModEq.mul_left_cancel' hn,fun h => h.mul_left'⟩
  simp only [e,h,mul_ite,mul_zero,pow_succ' _ j]

theorem wt_out {i l : ZMod p} (ne : l ≠ i) (x y a d : ℕ) (r : ZMod p) (Z : ℤ) :
    wt (a+1) d r ((put l y:ℤ)-put i x) Z =
      if matchAt p d 0 r ((put l y:ℤ)-put i x) Z then 1 else 0 := by
  have h : Exact p 0 ((put l y:ℤ)-put i x) := by
    rw [Exact,pow_zero,pow_one]
    refine ⟨one_dvd _,?_⟩
    rw [← Int.modEq_iff_dvd,Int.natCast_modEq_iff]
    intro he
    have e : (put i x : ZMod p) = put l y := (ZMod.natCast_eq_natCast_iff _ _ _).mpr he
    rw [put_cast,put_cast] at e
    exact ne e.symm
  rw [wt_exact _ _ (by omega : 0 < a+1) h,pow_zero]

def cross (a d : ℕ) (r : ZMod p) (z : ℕ → ℤ) (i : ZMod p) (x : ℕ) :=
  ∑ l : ZMod p, ∑ y ∈ range (p^a), if l ≠ i ∧
    matchAt p d 0 r ((put l y:ℤ)-put i x) (z (put l y)-z (put i x)) then 1 else 0

theorem load_step (hz : Lip p z) (a d : ℕ) (r i : ZMod p) (x : ℕ) :
    load (a+1) d r z (put i x) =
    cross a d r z i x + p * load a d r (child z i) x := by
  rw [load,sum_digits,cross]
  conv =>
    lhs
    rw [← sum_erase_add _ _ (mem_univ i)]
  conv =>
    rhs
    lhs
    rw [← sum_erase_add _ _ (mem_univ i)]
  simp only [ne_eq,not_true_eq_false,false_and,↓reduceIte,sum_const_zero,add_zero]
  congr 1
  · apply sum_congr rfl
    intro l hl
    have ne := (mem_erase.mp hl).1
    apply sum_congr rfl
    intro y _
    rw [wt_out ne]
    simp only [ne,not_false_eq_true,true_and]
  · rw [load,mul_sum]
    apply sum_congr rfl
    intro y _
    rw [dx,dy hz,wt_step]

def rays (f : ZMod p → ZMod p) (i r : ZMod p) :=
  univ.filter (fun l : ZMod p => l ≠ i ∧ shear f r l = shear f r i)

theorem unit_step (hz : Lip p z) (a : ℕ) (r i : ZMod p) (x : ℕ) :
    load (a+1) 0 r z (put i x) =
    (rays (root p z) i r).card * p^a + p * load a 0 r (child z i) x := by
  rw [load_step hz,cross,rays,card_filter,sum_mul]
  congr 1
  apply sum_congr rfl
  intro l _
  have e (y : ℕ) : matchAt p 0 0 r ((put l y:ℤ)-put i x) (z (put l y)-z (put i x)) ↔
      shear (root p z) r l = shear (root p z) r i := by
    rw [matchAt,pow_zero,one_mul,show 0+1+0=1 by decide,pow_one,
      ← ZMod.intCast_eq_intCast_iff,shear_iff]
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,
      ZMod.natCast_zmod_val,residue hz]
  simp only [e,sum_const,card_range,smul_eq_mul,mul_comm]

def next (p : ℕ) (z : ℕ → ℤ) (i j : ZMod p) := root p (child z i) j

def near (p : ℕ) [Fact p.Prime] (z : ℕ → ℤ) (i j : ZMod p) :=
  ∑ l : ZMod p, ∑ k : ZMod p, if l ≠ i ∧ root p z l = root p z i ∧
    next p z l k - l = next p z i j - i then 1 else 0

theorem next_match (hz : Lip p z) (i l j k : ZMod p) (x y : ℕ) :
    matchAt p 1 0 1 ((put l (put k y):ℤ)-put i (put j x))
      (z (put l (put k y)) - z (put i (put j x))) ↔
      root p z l = root p z i ∧ next p z l k - l = next p z i j - i := by
  have hn := Int.natCast_ne_zero.mpr (prime p).ne_zero
  have hp := (prime p).one_lt
  rw [matchAt, pow_one, ZMod.val_one, Nat.cast_one, mul_one]
  let X : ℤ := (put l (put k y):ℤ)-put i (put j x)
  have reduce (e : root p z l = root p z i) :
      z (put l (put k y)) - z (put i (put j x)) ≡ p * X [ZMOD (p:ℤ)^(0+1+1)] ↔
        next p z l k - l = next p z i j - i := by
    rw [digit_div hz l,digit_div hz i,e,add_sub_add_left_eq_sub,← mul_sub,sq]
    have eq {A B : ℤ} : p*A ≡ p*B [ZMOD (p:ℤ)*p] ↔ A ≡ B [ZMOD p] :=
      ⟨Int.ModEq.mul_left_cancel' hn,fun h => h.mul_left'⟩
    rw [eq,← ZMod.intCast_eq_intCast_iff]
    simp only [X,Int.cast_sub,Int.cast_natCast,put_cast,residue (hz.sub _),next]
    constructor <;> intro he <;> linear_combination he
  constructor
  · intro h
    have d := (h.of_dvd (dvd_pow_self _ (by decide))).dvd_iff.mpr (dvd_mul_right _ _)
    rw [← Int.modEq_iff_dvd,← ZMod.intCast_eq_intCast_iff,residue hz,residue hz] at d
    exact ⟨d.symm,(reduce d.symm).mp h⟩
  · exact fun h => (reduce h.1).mpr h.2

theorem next_step (hz : Lip p z) (a : ℕ) (i j : ZMod p) (x : ℕ) :
    load (a+2) 1 (1:ZMod p) z (put i (put j x)) =
    near p z i j * p^a + p * load (a+1) 1 (1:ZMod p) (child z i) (put j x) := by
  rw [load_step hz,cross,near,sum_mul]
  congr 1
  apply sum_congr rfl
  intro l _
  rw [sum_digits,sum_mul]
  simp only [next_match hz,sum_const,card_range,smul_eq_mul,mul_comm]

end Torus.Tree
