import TorusFiveArborOrbitRaySingle

namespace Torus.OrbitRay.Jet
open Finset Polynomial
open scoped Classical
noncomputable section

variable {K:Type} [Field K] {F G H:Plane K} {u v w:Power} {m n d e:ℕ}

variable {I:Type} [Fintype I] {t z:I→K} {i j k:I} {p:ℕ}

variable [Fintype K]

theorem Cloud.fence_roots (A:Cloud t z) (i:I):
    (fence t z i).roots=(holes t z i).val:=by
  rw [fence,roots_C_mul _ (inv_ne_zero (A.cross_ne i)),roots_prod_X_sub_C]

theorem Envelope.root_list (A:Envelope t z d F) (V:G∣F) (i:I):
    (traceOn t z i G).roots.card=G.totalDegree ∧
    (traceOn t z i G).roots≤2 • (holes t z i).val:=by
  obtain ⟨U,D,P,T⟩:=A.factor V i
  have E:=pow_ne_zero 2 (A.cloud.fence_nonzero i)
  have E₁:=ne_of_eq_of_ne T.symm E
  have M:=congrArg roots T
  rw [roots_mul E₁,roots_pow,A.cloud.fence_roots] at M
  refine ⟨?_,by rw [M];exact le_self_add⟩
  have B:=congrArg natDegree T
  rw [natDegree_pow,A.cloud.fence_degree A.count,natDegree_mul U (right_ne_zero_of_mul E₁)] at B
  have C₁:=congrArg Multiset.card M
  rw [Multiset.card_nsmul,Finset.card_val,A.cloud.holes_size A.count,Multiset.card_add] at C₁
  have :=card_roots' (traceOn t z i G)
  have :=card_roots' P
  omega

theorem Envelope.enough (A:Envelope t z d F) (V:G∣F) (i:I):
    G.totalDegree≤2*(traceOn t z i G).roots.toFinset.card:=by
  obtain ⟨E,M⟩:=A.root_list V i
  let U:=(traceOn t z i G).roots
  have D:U≤2 • U.toFinset.val:=by
    apply Multiset.le_iff_count.mpr
    intro x
    by_cases H:x∈U
    · have B:=Multiset.count_le_of_le x M
      rw [Multiset.count_nsmul,Multiset.count_eq_one_of_mem U.toFinset.nodup
        (Finset.mem_val.mpr (Multiset.mem_toFinset.mpr H))]
      rw [Multiset.count_nsmul] at B
      exact B.trans (Nat.mul_le_mul_left _ (Multiset.nodup_iff_count_le_one.mp
        (holes t z i).nodup x))
    rw [Multiset.count_eq_zero.mpr H]
    exact Nat.zero_le _
  have B:=Multiset.card_le_card D
  rw [Multiset.card_nsmul,Finset.card_val] at B
  exact E ▸ B

end
end Torus.OrbitRay.Jet
