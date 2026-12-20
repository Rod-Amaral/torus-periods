import TorusPencilSeries

/-! A missing nonzero slope makes a coefficient vanish at every fiber. -/
namespace Torus.Pencil
open Finset Polynomial Torus.Tree
noncomputable section
variable {p : ℕ} [Fact p.Prime] {ι : Type}

theorem deg_factors (s : Finset ι) (g : ι → ZMod p) :
    (factors s g).natDegree ≤ s.card := by
  refine (natDegree_prod_le s (fun i => 1 - C (g i) * X)).trans ?_
  calc
    _ ≤ ∑ _ ∈ s, (1 : ℕ) := by
      apply sum_le_sum
      intro i _
      exact (natDegree_sub_le _ _).trans (max_le (by simp)
        (natDegree_mul_le.trans (by simp)))
    _ = _ := by simp

theorem full_prod :
    factors (units p) id = (1 - X^(p-1) : (ZMod p)[X]) := by
  have hp := (prime p).two_le
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ (Function.injective_id (α:=ZMod p))
  · intro x
    change eval x _ = eval x _
    by_cases hz : x = 0
    · simp [hz,factors,eval_prod,zero_pow (show p-1 ≠ 0 by omega)]
    rw [eval_sub,eval_one,eval_pow,eval_X,ZMod.pow_card_sub_one_eq_one hz,sub_self]
    rw [factors,eval_prod]
    exact prod_eq_zero (mem_units.mpr (inv_ne_zero hz)) (by simp [hz])
  · rw [ZMod.card]
    have hd := deg_factors (units p) id
    rw [units_card] at hd
    exact max_lt (by omega) ((natDegree_sub_le _ _).trans_lt (by simp; omega))

theorem absent (s : Finset ι) (g : ι → ZMod p) (inj : Set.InjOn g ↑s)
    (nz : ∀ i ∈ s, g i ≠ 0) {n : ℕ} (size : n + s.card = p) (hn : n < p-1) :
    h s g n = 0 := by
  let t := units p \ s.image g
  let A := factors s g
  let B := factors t id
  have sub : s.image g ⊆ units p := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_units.mpr (nz i hi)
  have he : B * A = 1 - X^(p-1) := by
    have eq : A = factors (s.image g) id := by
      unfold A factors
      rw [prod_image inj]
      rfl
    rw [eq,← full_prod]
    exact prod_sdiff sub
  have hv : X^(p-1) ∣ A^p - 1 :=
    dvd_trans (pow_dvd_pow _ (Nat.sub_le _ _)) (vanish s g)
  have div : X^(p-1) ∣ A^(p-1)-B := by
    have m : X^(p-1) ∣ B*A - 1 := by rw [he,sub_right_comm,sub_self,zero_sub];simp
    have e : A^(p-1)-B = B * (A^p - 1) - (B*A - 1)*A^(p-1) := by
      rw [sub_mul,one_mul,mul_assoc B A,← pow_succ',Nat.sub_one_add_one (prime p).ne_zero]
      ring
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_right hv _) (dvd_mul_of_dvd_left m _)
  have lo := X_pow_dvd_iff.mp div n hn
  have bl : B.natDegree < n := by
    apply (deg_factors t id).trans_lt
    unfold t
    rw [card_sdiff_of_subset sub,units_card,card_image_of_injOn inj]
    have : s.card ≤ p-1 := by
      have hh := card_le_card sub
      rwa [units_card,card_image_of_injOn inj] at hh
    omega
  rw [coeff_sub,coeff_eq_zero_of_natDegree_lt bl,sub_zero] at lo
  exact lo

def fiber (f : ZMod p → ZMod p) (y : ZMod p) := univ.filter (fun j => f j = y)
def rest (f : ZMod p → ZMod p) (y : ZMod p) := univ.filter (fun j => f j ≠ y)

theorem cards (f : ZMod p → ZMod p) (y : ZMod p) :
    (fiber f y).card + (rest f y).card = p := by
  simpa only [fiber,rest,card_univ,ZMod.card] using
    (card_filter_add_card_filter_not (s:=univ) (fun j => f j = y))

theorem missing {f : ZMod p → ZMod p} (active : Active f)
    (inj : ∀ i, Set.InjOn (slope f i) ↑(outside f i)) {r : ZMod p} (nr : r ≠ 0)
    (avoid : ∀ i, ∀ j ∈ outside f i, slope f i j ≠ r) (y : ZMod p)
    (hy : y ∈ univ.image f) :
    h (rest f y) (fun i => (y-f i)⁻¹) ((fiber f y).card-1) = 0 := by
  obtain ⟨u,_,hu⟩ := mem_image.mp hy
  let s := rest f y
  let t := insert u s
  let a (i) := (y-f i)⁻¹
  let b (i) := if i = u then r⁻¹ else -a i * i
  have ns : u ∉ s := by simp [s,rest,hu]
  let n := (fiber f y).card-1
  have cn := cards f y
  have fp := card_pos.mpr (show (fiber f y).Nonempty from
    ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩)
  have sp : 0 < (rest f y).card := by
    obtain ⟨j,k,hjk⟩ := active
    by_cases hj : f j = y
    · exact card_pos.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,fun e => hjk (hj.trans e.symm)⟩⟩
    exact card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have hn : n < p-1 := by unfold n; omega
  obtain ⟨P,hP,cP,eP⟩ := homogeneous t a b n (by omega)
  have roots (x : ZMod p) (hx : x ∈ fiber f y) : eval x P = 0 := by
    have ex := (mem_filter.mp hx).2
    have eq : s = outside f x := by unfold s rest outside; rw [ex]
    let g (i) := a i*x+b i
    have gu : g u = r⁻¹ := by simp [g,a,b,hu]
    have gi (i) (hi : i ∈ s) : g i = (slope f x i)⁻¹ := by
      have ni : i ≠ u := fun h => ns (h ▸ hi)
      simp only [g,a,b,ite_eq_right ni,slope,ex]
      rw [inv_div,div_eq_mul_inv,← neg_sub (f i) y, inv_neg]
      ring
    have safe (i) (hi : i ∈ s) : g i ≠ g u := by
      rw [gi i hi,gu]
      exact inv_injective.ne (avoid x i (eq ▸ hi))
    have ig : Set.InjOn g ↑t := by
      intro i hi j hj he
      rcases mem_insert.mp hi with rfl|h1 <;> rcases mem_insert.mp hj with rfl|h2
      · rfl
      · exact (safe j h2 he.symm).elim
      · exact (safe i h1 he).elim
      rw [gi i h1,gi j h2] at he
      exact inj x (eq ▸ h1) (eq ▸ h2) (inv_injective he)
    have nz (i) (hi : i ∈ t) : g i ≠ 0 := by
      rcases mem_insert.mp hi with rfl|hs
      · exact gu.symm ▸ inv_ne_zero nr
      have ne : f i ≠ y := (mem_filter.mp hs).2
      have ix : i ≠ x := fun h => ne (h ▸ ex)
      rw [gi i hs,slope,ex]
      exact inv_ne_zero (div_ne_zero (sub_ne_zero.mpr ne) (sub_ne_zero.mpr ix))
    have size : n + t.card = p := by
      unfold n t
      rw [card_insert_of_notMem ns]
      change _ + ((rest f y).card + 1) = _
      omega
    rw [eP]
    exact absent t g ig nz size hn
  have zero := P.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
    (f:=fun i : ↥(fiber f y) => i.val) Subtype.val_injective
    (fun i => roots i i.property) (by rw [Fintype.card_coe]; unfold n at hP; omega)
  have eq : factors t a = factors s a := by
    unfold factors t
    rw [prod_insert ns]
    simp [a,hu]
  rw [zero,coeff_zero,h,eq] at cP
  exact cP.symm

#print axioms missing
end
end Torus.Pencil
