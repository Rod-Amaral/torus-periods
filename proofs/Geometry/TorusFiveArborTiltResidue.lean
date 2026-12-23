import TorusFiveArborTiltParity
namespace Torus.Pencil.Rows
open Finset Polynomial Torus.Tree
noncomputable section
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]

def fiber (f : ι → ZMod p) (y : ZMod p) := univ.filter (fun j => f j = y)
def rest (f : ι → ZMod p) (y : ZMod p) := univ.filter (fun j => f j ≠ y)

omit [Fact p.Prime] in
theorem cards (f : ι → ZMod p) (y : ZMod p) :
    (fiber f y).card + (rest f y).card = Fintype.card ι := by
  simpa only [fiber,rest,card_univ] using
    (card_filter_add_card_filter_not (s:=univ) (fun j => f j = y))

def whole (f : ι → ZMod p) : (ZMod p)[X] := ∏ i, (X - C (f i))
def other (f : ι → ZMod p) (y : ZMod p) : (ZMod p)[X] :=
  ∏ i ∈ rest f y, (X - C (f i))
def mult (f : ι → ZMod p) (y : ZMod p) := (fiber f y).card

theorem factor (f : ι → ZMod p) (y : ZMod p) :
    whole f = (X-C y)^mult f y * other f y := by
  have eq := prod_filter_mul_prod_filter_not univ (fun i => f i = y)
    (fun i => X-C (f i))
  have ee : ∏ i ∈ fiber f y, (X-C (f i)) = (X-C y)^mult f y := by
    refine (prod_congr rfl ?_).trans (prod_const (s:=fiber f y) (X-C y))
    intro i hi
    rw [(mem_filter.mp hi).2]
  exact eq.symm.trans (congrArg (· * other f y) ee)

theorem deg_other (f : ι → ZMod p) (y : ZMod p) :
    (other f y).natDegree + mult f y = Fintype.card ι := by
  rw [other,natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simpa [mult,natDegree_X_sub_C,Nat.add_comm] using cards f y

theorem deg_whole (f : ι → ZMod p) : (whole f).natDegree = Fintype.card ι := by
  rw [whole,natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp

omit [Fact p.Prime] in
theorem mult_pos (f : ι → ZMod p) {y} (hy : y ∈ univ.image f) : 0 < mult f y := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem shift (f : ι → ZMod p) (y : ZMod p)
    (size:mult f y≤p) (hz : h (rest f y) (fun i => (y-f i)⁻¹) (mult f y-1) = 0) :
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
  obtain ⟨B,hB⟩ := cut s g (mult f y) size hz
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

def block (f : ι → ZMod p) (y : ZMod p) : (ZMod p)[X] :=
  (X-C y)^mult f y

theorem all_blocks (f : ι → ZMod p) :
    ∏ y ∈ univ.image f, block f y = whole f := by
  have eq := prod_fiberwise_of_maps_to' (g:=f) (s:=univ) (t:=univ.image f)
    (fun i hi => mem_image_of_mem f hi) (fun y => X-C y)
  simp_rw [prod_const] at eq
  exact eq

theorem coprime (f : ι → ZMod p) {x y : ZMod p} (ne : x ≠ y) :
    IsCoprime (block f x) (block f y) :=
  (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ne))).pow

theorem divides (f : ι → ZMod p) {x y : ZMod p} (ne : x ≠ y) :
    block f x ∣ other f y := by
  have h : block f x ∣ whole f := by rw [factor f x]; exact dvd_mul_right _ _
  rw [factor f y] at h
  exact (coprime f ne).dvd_of_dvd_mul_left h

structure Piece (f : ι → ZMod p) (y : ZMod p) (H K : (ZMod p)[X]) : Prop where
  degH : H.natDegree ≤ Fintype.card ι-1
  degK : K.natDegree ≤ Fintype.card ι-1
  roots : ∀ x ∈ univ.image f, eval x H = 0
  match_y : block f y ∣ K - 1
  vanish : ∀ x, x ≠ y → block f x ∣ K
  identity : wr (whole f) H = whole f * K

theorem piece (f : ι → ZMod p) (y : ZMod p)
    (size:mult f y≤p) (hz : h (rest f y) (fun i => (y-f i)⁻¹) (mult f y-1) = 0) :
    ∃ H K, Piece f y H K := by
  obtain ⟨c,hc⟩ := shift f y size hz
  let m := mult f y
  let z := X - C y
  let B := other f y
  let s := range (m-1)
  let d (j : ℕ) := c j / ((↑(j+1) : ZMod p) - m)
  let H (j : ℕ) := C (d j) * B * z^(j+1)
  let K (j : ℕ) := C (c j) * B * z^j
  have hb : B.natDegree + m = Fintype.card ι := deg_other f y
  have degree (a : ZMod p) (j : ℕ) (hj : j < m) :
      (C a * B * z^j).natDegree ≤ Fintype.card ι-1 := by
    refine natDegree_mul_le.trans ?_
    have le := natDegree_C_mul_le a B
    rw [natDegree_pow,show z.natDegree = 1 from natDegree_X_sub_C y,mul_one]
    omega
  refine ⟨∑ j ∈ s, H j,∑ j ∈ s, K j,?_,?_,?_,hc,?_,?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ (fun j hj =>
      degree _ _ (by have := mem_range.mp hj;omega))
  · exact natDegree_sum_le_of_forall_le _ _ (fun j hj =>
      degree _ _ (by have := mem_range.mp hj;omega))
  · intro x hx
    change evalRingHom x (∑ j ∈ s, H j) = 0
    rw [map_sum]
    apply sum_eq_zero
    intro j _
    change eval x (H j) = 0
    unfold H
    rw [eval_mul,eval_mul,eval_pow]
    by_cases ne : x = y
    · simp [ne,z]
    have eb : eval x B = 0 := by
      obtain ⟨Q,hQ⟩ := divides f ne
      have pos := mult_pos f hx
      rw [show B = block f x*Q from hQ,block,eval_mul,eval_pow,eval_sub,eval_X,eval_C,
        sub_self,zero_pow pos.ne',zero_mul]
    rw [eb,mul_zero,zero_mul]
  · intro x ne
    exact dvd_sum (fun j _ => dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (divides f ne) _) _)
  rw [wr_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [factor f y]
  have lt : j < m-1 := mem_range.mp hj
  exact integrate B y (c j) m j (by omega) (by omega)
#print axioms piece

end
end Torus.Pencil.Rows
