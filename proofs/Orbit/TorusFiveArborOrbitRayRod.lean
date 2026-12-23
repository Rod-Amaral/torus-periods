import TorusFiveArborOrbitRayDual

namespace Torus.OrbitRay.Jet
open Finset Polynomial
open scoped Classical
noncomputable section

variable {K:Type} [Field K] {F G H:Plane K} {u v w:Power} {m n d e:ℕ}

variable {I:Type} [Fintype I] {t z:I→K} {i j k:I} {p:ℕ}

def stick (t z:I→K) (j:I):Plane K:=
  MvPolynomial.X true+MvPolynomial.C (t j)*MvPolynomial.X false-MvPolynomial.C (z j)

def hedge (t z:I→K) (U:Finset I):Plane K:=∏j∈U,stick t z j

omit [Fintype I] in
theorem hedge_size (t z:I→K) (U:Finset I):(hedge t z U).totalDegree≤U.card:=by
  induction U using Finset.induction_on with
  | empty=>simp [hedge]
  | @insert j U H V=>
    rw [hedge,prod_insert H,card_insert_of_notMem H,add_comm]
    apply (MvPolynomial.totalDegree_mul ..).trans
    apply Nat.add_le_add _ V
    apply (MvPolynomial.totalDegree_sub ..).trans
    apply max_le _ (by simp)
    apply (MvPolynomial.totalDegree_add ..).trans
    apply max_le (by simp)
    exact (MvPolynomial.totalDegree_mul ..).trans (by simp)

omit [Fintype I] in
theorem hedge_in (t z:I→K) {U:Finset I} (h:i∈U):traceOn t z i (hedge t z U)=0:=by
  rw [hedge,map_prod]
  apply prod_eq_zero h
  simp [stick]

theorem Cloud.stick_eq (A:Cloud t z) (E:i≠j):
    traceOn t z i (stick t z j)=C (t j-t i)*(X-C (slope t z i j)):=by
  have B:=congrArg (C:K→+* K[X]) (A.ident E)
  simp only [map_sub,map_mul] at B
  simp [stick]
  linear_combination B

theorem Cloud.hedge_out (A:Cloud t z) {U:Finset I} (h:i∉U) {P:K[X]}
    (V:∀j∈U,P.eval (slope t z i j)=0):traceOn t z i (hedge t z U)∣P:=by
  induction U using Finset.induction_on generalizing P with
  | empty=>simp [hedge]
  | @insert j U H B=>
    have E:i≠j:=fun e=>h (by rw [e];exact mem_insert_self ..)
    have D:t j-t i≠0:=sub_ne_zero.mpr (A.inj.ne E.symm)
    have R:X-C (slope t z i j)∣P:=dvd_iff_isRoot.mpr (V j (mem_insert_self ..))
    obtain ⟨Q,rfl⟩:=R
    have V₁ (k:I) (L:k∈U):Q.eval (slope t z i k)=0:=by
      have W:=V k (mem_insert_of_mem L)
      rw [eval_mul,eval_sub,eval_X,eval_C] at W
      apply (mul_eq_zero.mp W).resolve_left
      intro b
      have f:=A.sec i
        (show k∈univ.erase i from mem_erase.mpr
          ⟨fun e=>h (by rw [←e];exact mem_insert_of_mem L),mem_univ _⟩)
        (mem_erase.mpr ⟨E.symm,mem_univ _⟩) (sub_eq_zero.mp b)
      exact H (f ▸ L)
    obtain ⟨D₁,rfl⟩:=B (fun e=>h (mem_insert_of_mem e)) V₁
    refine ⟨C (t j-t i)⁻¹*D₁,?_⟩
    unfold hedge
    rw [prod_insert H,map_mul,A.stick_eq E]
    have C₁:C (t j-t i)*C (t j-t i)⁻¹=1:=by rw [←map_mul,mul_inv_cancel₀ D,map_one]
    linear_combination -(X-C (slope t z i j))*traceOn t z i (∏k∈U,stick t z k)*D₁*C₁

theorem Cloud.coincide (A:Cloud t z) (E:i≠j):
    linePt t z i (slope t z i j)=linePt t z j (slope t z i j):=by
  funext b
  cases b<;>simp [linePt,A.matching E]

theorem Cloud.hedge_degree (A:Cloud t z) {U:Finset I} (h:i∉U):
    (traceOn t z i (hedge t z U)).natDegree=U.card:=by
  have B (j:I) (J:j∈U):i≠j:=fun e=>h (e.symm ▸ J)
  have D (j:I) (J:j∈U):t j-t i≠0:=sub_ne_zero.mpr (A.inj.ne (B j J).symm)
  rw [hedge,map_prod,natDegree_prod]
  · trans ∑_j∈U,1
    · apply sum_congr rfl
      intro j J
      rw [A.stick_eq (B j J),natDegree_C_mul (D j J),natDegree_X_sub_C]
    simp
  intro j J
  rw [A.stick_eq (B j J)]
  exact mul_ne_zero (C_ne_zero.mpr (D j J)) (X_sub_C_ne_zero _)

end
end Torus.OrbitRay.Jet
