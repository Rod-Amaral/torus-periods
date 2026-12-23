import TorusFiveNeedleLocal

/-! A set of p+2 affine points with only horizontal triples. -/
namespace Torus.Needle
open Finset Polynomial Torus.Tree
noncomputable section
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]
open Torus.Pencil (h factors cut homogeneous wr wr_sum integrate)
variable {x y : ι → ZMod p}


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
  degH : H.natDegree ≤ Fintype.card ι - 1
  degK : K.natDegree ≤ Fintype.card ι - 1
  roots : ∀ x ∈ univ.image f, eval x H = 0
  match_y : block f y ∣ K - 1
  vanish : ∀ x, x ≠ y → block f x ∣ K
  identity : wr (whole f) H = whole f * K

theorem piece (f : ι → ZMod p) (y : ZMod p)
    (hm : mult f y≤p) (hz : h (rest f y) (fun i => (y-f i)⁻¹) (mult f y-1) = 0) :
    ∃ H K, Piece f y H K := by
  obtain ⟨c,hc⟩ := shift f y hm hz
  let m := mult f y
  let z := X - C y
  let B := other f y
  let s := range (m-1)
  let d (j : ℕ) := c j / ((↑(j+1) : ZMod p) - m)
  let H (j : ℕ) := C (d j) * B * z^(j+1)
  let K (j : ℕ) := C (c j) * B * z^j
  have hb : B.natDegree + m = Fintype.card ι := deg_other f y
  have degree (a : ZMod p) (j : ℕ) (hj : j < m) :
      (C a * B * z^j).natDegree ≤ Fintype.card ι - 1 := by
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

end
end Torus.Needle
