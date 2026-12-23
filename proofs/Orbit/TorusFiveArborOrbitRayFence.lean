import TorusFiveArborOrbitRayCloud

namespace Torus.OrbitRay.Jet
open Finset Polynomial
open scoped Classical
noncomputable section

variable {K:Type} [Field K] {F G H:Plane K} {u v w:Power} {m n d e:ℕ}

variable {I:Type} [Fintype I] {t z:I→K} {i j k:I} {p:ℕ}

variable [Fintype K]

def holes (t z:I→K) (i:I):Finset K:=univ\secants t z i

def fence (t z:I→K) (i:I):K[X]:=
  C (cross t i)⁻¹ * ∏u∈holes t z i,(X-C u)

theorem Cloud.holes_size (A:Cloud t z) (N:Fintype.card I+d=Fintype.card K+1)
    (i:I):(holes t z i).card=d:=by
  have B:=Fintype.card_pos_iff.mpr (show Nonempty I from ⟨i⟩)
  rw [holes,card_sdiff_of_subset (subset_univ _),secants,card_image_of_injOn (A.sec i),
    card_erase_of_mem (mem_univ i),card_univ,card_univ]
  omega

theorem Cloud.fence_degree (A:Cloud t z) (N:Fintype.card I+d=Fintype.card K+1)
    (i:I):(fence t z i).natDegree=d:=by
  rw [fence,natDegree_C_mul (inv_ne_zero (A.cross_ne i)),
    natDegree_prod_of_monic _ _ (fun u _=>monic_X_sub_C u)]
  simp [A.holes_size N]

theorem Cloud.fence_nonzero (A:Cloud t z) (i:I):fence t z i≠0:=by
  exact mul_ne_zero (C_ne_zero.mpr (inv_ne_zero (A.cross_ne i)))
    (prod_ne_zero_iff.mpr fun _ _=>X_sub_C_ne_zero _)

theorem Cloud.latch (A:Cloud t z) {s:K} (H:s∈secants t z i):
    (fence t z i).eval s*(others t z i s*cross t i)=
    ∏u∈univ.erase s,(s-u):=by
  have E:holes t z i=univ.erase s\(secants t z i).erase s:=by
    ext x
    simp only [holes,mem_sdiff,mem_erase,mem_univ]
    by_cases V:x=s
    · simp [V,H]
    simp [V]
  rw [fence,E,eval_mul,eval_C,eval_prod,others]
  simp only [eval_sub,eval_X,eval_C]
  rw [mul_assoc,←mul_assoc (∏u∈_,(s-u)),prod_sdiff (erase_subset_erase _ (subset_univ _)),
    mul_left_comm,inv_mul_cancel₀ (A.cross_ne i),mul_one]

theorem door_ne (s:K):(∏u∈univ.erase s,(s-u))≠0:=
  prod_ne_zero_iff.mpr fun _ h=>sub_ne_zero.mpr (mem_erase.mp h).1.symm

theorem Cloud.fence_pass (A:Cloud t z) (E:i≠j):
    (fence t z i).eval (slope t z i j)≠0:=
  left_ne_zero_of_mul (by rw [A.latch (mem_sec E)];exact door_ne _ :
    (fence t z i).eval (slope t z i j)*(others t z i (slope t z i j)*cross t i)≠0)

theorem Cloud.fence_flip (A:Cloud t z) (E:i≠j):
    (fence t z i).eval (slope t z i j)= -(fence t z j).eval (slope t z i j):=by
  have X₀:=A.latch (i:=i) (mem_sec E)
  have Y:=A.latch (i:=j) (mem_sec E.symm)
  rw [slope_flip t z i j] at Y
  have J:=right_ne_zero_of_mul (ne_of_eq_of_ne X₀ (door_ne _))
  apply mul_right_cancel₀ J
  rw [X₀,A.pair E,neg_mul_neg,Y]

end
end Torus.OrbitRay.Jet
