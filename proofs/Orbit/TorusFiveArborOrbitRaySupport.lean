import TorusFiveArborOrbitRayCancel
namespace Torus.OrbitRay
open Finset Polynomial
open scoped Classical
noncomputable section
variable {R : Type} [CommRing R] {w v c : ℕ→R} {d s p a b n j r : ℕ}

variable {K:Type} [Field K] {A B D M:K[X]} {f g:ℕ→K[X]}
variable {I:Type} [Fintype I] {t z u V:I→K} {H:I→I→K}

theorem kernel [Fintype K] {J:Type} [Fintype J] (G:I→J→K)
    (H:Fintype.card J<Fintype.card I):
    ∃u:I→K,(∃i,u i≠0) ∧ ∀j,∑i,u i*G i j=0:=by
  let f (u:I→K) (j:J):K:=∑i,u i*G i j
  have P:Fintype.card (J→K)<Fintype.card (I→K):=by
    simp only [Fintype.card_fun]
    exact Nat.pow_lt_pow_right Fintype.one_lt_card H
  obtain ⟨x,y,D,E⟩:=Fintype.exists_ne_map_eq_of_card_lt f P
  refine ⟨fun i=>x i-y i,?_,?_⟩
  · by_contra! L
    exact D (funext fun i=>sub_eq_zero.mp (L i))
  intro j
  simp_rw [sub_mul,sum_sub_distrib]
  exact sub_eq_zero.mpr (congrFun E j)

theorem Kill.sum_zero (P:Kill t u n) (D:A.natDegree<n):∑i,u i*A.eval (t i)=0:=by
  rw [←sum_C_mul_X_pow_eq A,Polynomial.sum]
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,Finset.mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro j J
  have G:=P j ((le_natDegree_of_ne_zero (mem_support_iff.mp J)).trans_lt D)
  simp_rw [mul_left_comm (u _) (A.coeff j),←Finset.mul_sum,G,mul_zero]

theorem Kill.support (P:Kill t u n) (J:Function.Injective t) (W:∃i,u i≠0):
    n<(univ.filter fun i=>u i≠0).card:=by
  by_contra! L
  let S:=univ.filter fun i=>u i≠0
  obtain ⟨i,X⟩:=W
  have I₁:i∈S:=mem_filter.mpr ⟨mem_univ i,X⟩
  let A:=∏j∈S.erase i,(Polynomial.X-C (t j))
  have D:A.natDegree<n:=by
    rw [show A=∏j∈S.erase i,(Polynomial.X-C (t j)) from rfl,natDegree_finsetProd_X_sub_C_eq_card,
      card_erase_of_mem I₁]
    have K:=card_pos.mpr (show S.Nonempty from ⟨i,I₁⟩)
    change S.card≤n at L
    omega
  have E:=P.sum_zero D
  rw [sum_eq_single_of_mem i (mem_univ _)] at E
  · apply (mul_ne_zero X _) E
    rw [show A=∏j∈S.erase i,(Polynomial.X-C (t j)) from rfl,eval_prod]
    apply prod_ne_zero_iff.mpr
    intro j M
    rw [eval_sub,eval_X,eval_C]
    exact sub_ne_zero.mpr (J.ne (mem_erase.mp M).1.symm)
  intro j _ N
  by_cases Z:u j=0
  · rw [Z,zero_mul]
  have C₁:j∈S.erase i:=mem_erase.mpr ⟨N,mem_filter.mpr ⟨mem_univ j,Z⟩⟩
  rw [show A=∏j∈S.erase i,(Polynomial.X-C (t j)) from rfl,eval_prod,
    prod_eq_zero C₁,mul_zero]
  simp

end
end Torus.OrbitRay
