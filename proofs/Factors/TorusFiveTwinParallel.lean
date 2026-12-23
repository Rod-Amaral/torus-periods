import TorusFiveTwinPartition
namespace Torus.Mirror
open Finset
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime]
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {A B : ZMod q → ZMod q}

theorem apart.slopes (h : apart A B) {i j:Q} (hi : A i=0) (hj : A j=0) : B i=B j := by
  by_contra ne
  let x := (B i*i-B j*j)/(B i-B j)
  have e : x*(B i-B j)=B i*i-B j*j := div_mul_cancel₀ _ (sub_ne_zero.mpr ne)
  have eq := h i j x (by rw [hi,hj];linear_combination e)
  exact ne (by rw [eq])

theorem apart.nonzero (h : apart A B) {i:Q} (hi : A i=0) : B i≠0 := by
  intro n
  have e := h i (i+1) (i+1) (by simp [hi,n])
  exact one_ne_zero (show (1:Q)=0 by linear_combination -e)

theorem apart.parallel (h : apart A B) (big : 7≤q) : ∃ k:Q, k≠0 ∧ ∀ i, A i=0 ∧ B i=k := by
  let E := univ.filter (fun i => A i≠0)
  have small : E.card≤2 := h.few big
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card
    (show E.card<(univ : Finset Q).card by rw [card_univ,ZMod.card];omega)
  have zero : A i=0 := by simpa [E] using hi
  have iz := h.nonzero zero
  have all (j) : A j=0 := by
    by_contra n
    let l (x:Q) := x-A j*(x-j)^2/B i
    have e (x:Q) : B i*(x-l x)=A j*(x-j)^2 := by
      unfold l
      rw [sub_sub_cancel,mul_div_cancel₀ _ iz]
    have into (x:Q) : l x∈E := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,fun z => ?_⟩
      have g := h (l x) j x (by rw [z,h.slopes z zero,h.tangent n];simpa using e x)
      exact n (g ▸ z)
    have atmost (y:Q) (_ : y∈E) : (univ.filter fun x => l x=y).card≤2 := by
      by_contra! no
      obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp no
      have val {x} (hx : x∈univ.filter fun v => l v=y) :
          B i*(x-y)=A j*(x-j)^2 := by rw [←(mem_filter.mp hx).2];exact e x
      have diff {v w:Q} (hv : v∈univ.filter fun x => l x=y)
          (hw : w∈univ.filter fun x => l x=y) (vw : v≠w) :
          B i=A j*(v+w-2*j) := by
        apply mul_left_cancel₀ (sub_ne_zero.mpr vw)
        linear_combination val hv-val hw
      apply bc
      apply mul_left_cancel₀ n
      linear_combination diff ha hc ac - diff ha hb ab
    have b := sum_le_sum atmost
    rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem (fun x _ => into x),
      card_univ,ZMod.card,sum_const,smul_eq_mul] at b
    omega
  exact ⟨_,iz,fun j => ⟨all j,h.slopes (all j) zero⟩⟩

#print axioms apart.parallel
end Torus.Mirror
