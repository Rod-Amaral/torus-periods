import TorusFiveArborOrbitRayRod

namespace Torus.OrbitRay.Jet
open Finset Polynomial
open scoped Classical
noncomputable section

variable {K:Type} [Field K] {F G H:Plane K} {u v w:Power} {m n d e:ℕ}

variable {I:Type} [Fintype I] {t z:I→K} {i j k:I} {p:ℕ}

variable [Fintype K]

theorem Cloud.patch (A:Cloud t z) (N:Fintype.card I+d=Fintype.card K+1)
    (U:Finset I):∃F:Plane K,F.totalDegree≤2*d ∧ ∀i∈U,traceOn t z i F=fence t z i^2:=by
  induction U using Finset.induction_on with
  | empty=>exact ⟨0,by simp,by simp⟩
  | @insert i U h ih=>
    obtain ⟨F,L,M⟩:=ih
    let P:=fence t z i^2-traceOn t z i F
    have B:P.natDegree≤2*d:=by
      apply (natDegree_sub_le ..).trans
      exact max_le (by rw [natDegree_pow,A.fence_degree N]) ((traceOn_size ..).trans L)
    have V (j:I) (J:j∈U):P.eval (slope t z i j)=0:=by
      have E:i≠j:=fun e=>h (e.symm ▸ J)
      unfold P
      rw [eval_sub,eval_pow,traceOn_eval,A.coincide E,←traceOn_eval,
        M j J,eval_pow,A.fence_flip E,neg_sq,sub_self]
    by_cases D:P=0
    · refine ⟨F,L,?_⟩
      intro j J
      rcases mem_insert.mp J with rfl|J
      · exact (sub_eq_zero.mp D).symm
      exact M j J
    obtain ⟨Q,T⟩:=A.hedge_out h V
    have R:=ne_of_eq_of_ne T.symm D
    rw [T,natDegree_mul (left_ne_zero_of_mul R) (right_ne_zero_of_mul R),A.hedge_degree h] at B
    refine ⟨F+hedge t z U*lit Q,(MvPolynomial.totalDegree_add ..).trans
      (max_le L ((MvPolynomial.totalDegree_mul ..).trans
        ((Nat.add_le_add (hedge_size t z U) (lit_size Q)).trans B))),?_⟩
    intro j J
    rw [map_add,map_mul,traceOn_lit]
    rcases mem_insert.mp J with rfl|J
    · rw [←T]
      unfold P
      ring
    rw [hedge_in t z J,zero_mul,add_zero,M j J]

structure Envelope (t z:I→K) (d:ℕ) (F:Plane K):Prop where
  cloud:Cloud t z
  count:Fintype.card I+d=Fintype.card K+1
  bound:F.totalDegree≤2*d
  along:∀i,traceOn t z i F=fence t z i^2

theorem Cloud.cover (A:Cloud t z) (N:Fintype.card I+d=Fintype.card K+1):
    ∃F:Plane K,Envelope t z d F:=by
  obtain ⟨F,B,V⟩:=A.patch N univ
  exact ⟨F,A,N,B,fun i=>V i (mem_univ _)⟩

theorem Envelope.along_ne (A:Envelope t z d F) (i:I):traceOn t z i F≠0:=by
  rw [A.along]
  exact pow_ne_zero _ (A.cloud.fence_nonzero i)

theorem Envelope.factor (A:Envelope t z d F) (V:G∣F) (i:I):
    traceOn t z i G≠0 ∧ (traceOn t z i G).natDegree=G.totalDegree ∧
    traceOn t z i G∣fence t z i^2:=by
  have E:=A.along_ne i
  have D:(traceOn t z i F).natDegree=2*d:=by
    rw [A.along,natDegree_pow,A.cloud.fence_degree A.count]
  have Z:=A.bound
  obtain ⟨H,rfl⟩:=V
  rw [map_mul] at E D
  have U:=left_ne_zero_of_mul E
  refine ⟨U,?_,by rw [←A.along,map_mul];exact dvd_mul_right ..⟩
  have G₀:G≠0:=fun e=>U (by rw [e,map_zero])
  have H₀:H≠0:=fun e=>(right_ne_zero_of_mul E) (by rw [e,map_zero])
  rw [deg_mul G₀ H₀] at Z
  rw [natDegree_mul U (right_ne_zero_of_mul E)] at D
  have :=traceOn_size t z i G
  have :=traceOn_size t z i H
  omega

end
end Torus.OrbitRay.Jet
