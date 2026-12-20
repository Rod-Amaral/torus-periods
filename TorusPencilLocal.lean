import TorusPencilMissing

/-! The inverse product can be truncated below the usual last term. -/
namespace Torus.Pencil
open Finset Polynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime] {ι : Type}

def whole (f : ZMod p → ZMod p) : (ZMod p)[X] := ∏ i, (X - C (f i))
def other (f : ZMod p → ZMod p) (y : ZMod p) : (ZMod p)[X] :=
  ∏ i ∈ rest f y, (X - C (f i))
def mult (f : ZMod p → ZMod p) (y : ZMod p) := (fiber f y).card

theorem factor (f : ZMod p → ZMod p) (y : ZMod p) :
    whole f = (X-C y)^mult f y * other f y := by
  have eq := prod_filter_mul_prod_filter_not univ (fun i => f i = y)
    (fun i => X-C (f i))
  have ee : ∏ i ∈ fiber f y, (X-C (f i)) = (X-C y)^mult f y := by
    refine (prod_congr rfl ?_).trans (prod_const (s:=fiber f y) (X-C y))
    intro i hi
    rw [(mem_filter.mp hi).2]
  exact eq.symm.trans (congrArg (· * other f y) ee)

theorem deg_other (f : ZMod p → ZMod p) (y : ZMod p) :
    (other f y).natDegree + mult f y = p := by
  rw [other,natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simpa [mult,natDegree_X_sub_C,Nat.add_comm] using cards f y

theorem deg_whole (f : ZMod p → ZMod p) : (whole f).natDegree = p := by
  rw [whole,natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp [ZMod.card]

theorem mult_pos (f : ZMod p → ZMod p) {y} (hy : y ∈ univ.image f) : 0 < mult f y := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem coeff_total (s : Finset ι) (G : ι → (ZMod p)[X]) (n : ℕ) :
    (∑ i ∈ s, G i).coeff n = ∑ i ∈ s, (G i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih => rw [sum_insert hi,sum_insert hi,coeff_add,ih]

theorem cut (s : Finset ι) (g : ι → ZMod p) (m : ℕ) (hm : m ≤ p)
    (hz : h s g (m-1) = 0) :
    X^m ∣ factors s g * (∑ j ∈ range (m-1), C (h s g j) * X^j) - 1 := by
  let A := factors s g
  let L := ∑ j ∈ range (m-1), C (h s g j) * X^j
  have half : X^m ∣ A^(p-1) - L := by
    rw [X_pow_dvd_iff]
    intro n hn
    rw [coeff_sub,sub_eq_zero]
    unfold L
    rw [coeff_total]
    simp_rw [coeff_C_mul_X_pow]
    simp only [sum_ite_eq,mem_range]
    split
    · rfl
    next hle =>
      rw [show n=m-1 by omega]
      exact hz
  have one : X^m ∣ A^p-1 := dvd_trans (pow_dvd_pow _ hm) (vanish s g)
  have he : A*L-1 = (A^p-1) - A*(A^(p-1)-L) := by
    rw [mul_sub,← pow_succ',Nat.sub_one_add_one (Torus.Tree.prime p).ne_zero]
    ring
  change X^m ∣ A*L-1
  rw [he]
  exact dvd_sub one (dvd_mul_of_dvd_right half _)

theorem shift (f : ZMod p → ZMod p) (y : ZMod p)
    (hz : h (rest f y) (fun i => (y-f i)⁻¹) (mult f y-1) = 0) :
    ∃ c : ℕ → ZMod p, (X-C y)^mult f y ∣
      (∑ j ∈ range (mult f y-1), C (c j)*other f y*(X-C y)^j) - 1 := by
  let s := rest f y
  let g (i) := (y-f i)⁻¹
  let k := ∏ i ∈ s, g i
  let z := C y - X
  have hs : (factors s g).comp z = C k * other f y := by
    unfold factors k other
    rw [Polynomial.prod_comp,map_prod,← prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    have ne : y-f i ≠ 0 := sub_ne_zero.mpr (Ne.symm (mem_filter.mp hi).2)
    have h1 : C (g i) * (C y-C (f i)) = (1 : (ZMod p)[X]) := by
      unfold g
      rw [← map_sub,← map_mul,inv_mul_cancel₀ ne,map_one]
    rw [sub_comp,one_comp,mul_comp,C_comp,X_comp]
    unfold z
    linear_combination -h1
  obtain ⟨B,hB⟩ := cut s g (mult f y) (by have := deg_other f y;omega) hz
  have eq := congrArg (fun P : (ZMod p)[X] => P.comp z) hB
  rw [sub_comp,one_comp,mul_comp,hs,Polynomial.sum_comp,mul_comp,pow_comp,X_comp] at eq
  have ez : z = -1 * (X-C y) := by unfold z; ring
  refine ⟨fun j => k * h s g j * (-1)^j, ?_⟩
  have dvd : (X-C y)^mult f y ∣ z^mult f y * B.comp z := by
    rw [ez,mul_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  rw [← eq] at dvd
  refine Eq.mpr (congrArg (fun P => (X-C y)^mult f y ∣ P) ?_) dvd
  rw [Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [map_mul,map_mul,map_pow,map_neg,map_one,mul_comp,pow_comp,C_comp,X_comp,ez,mul_pow]
  ring

#print axioms shift
end
end Torus.Pencil
