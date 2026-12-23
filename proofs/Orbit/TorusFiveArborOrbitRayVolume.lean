import TorusFiveArborOrbitRayCharge

namespace Torus.OrbitRay
open Finset TangentProof
open scoped Classical
noncomputable section

variable {p q m n k N c : ℕ} {I:Type} {f:I→Point} {U:Finset I} {i j l:I} {g:Point→Point→ℕ}

variable {r s:ℕ}

theorem mass (g:Point→Point→ℕ) (H:Law m n c g) (hu:OnGrid m n U f) (hi:i∈U):
    ∑ j∈U,g (f i) (f j) ≤ c+g (f i) (f i):=by
  rw [←sum_erase_add _ _ hi]
  exact Nat.add_le_add_right (H _ _ hu i hi) _

theorem at_cell (H:Law r s c (charge m n k)) (hk:2≤k)
    (hu:OnGrid r s U f) (hi:i∈U):
    U.card + (k-2)*(U.filter fun j=>position m n (f i)=position m n (f j)).card ≤ c+(k-1):=by
  have B:=mass _ H hu hi
  simp only [charge,sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,mul_one,ite_true] at B
  rw [mul_comm]
  omega

theorem all_cells (H:Law r s c (charge m n k)) (hk:2≤k)
    (hu:OnGrid r s U f) (z:ZMod m × ZMod n):
    U.card + (k-2)*(U.filter fun j=>position m n (f j)=z).card ≤ c+(k-1):=by
  by_cases a:∃j∈U,position m n (f j)=z
  · obtain ⟨j,hj,hz⟩:=a
    simpa only [hz,eq_comm (a:=z)] using at_cell H hk hu hj
  push Not at a
  rw [filter_false_of_mem a,card_empty,mul_zero,add_zero]
  rcases U.eq_empty_or_nonempty with h|⟨j,hj⟩
  · simp [h]
  exact le_trans (Nat.le_add_right _ _) (at_cell H hk hu hj)

theorem volume [NeZero m] [NeZero n] (H:Law r s c (charge m n k)) (hk:2≤k)
    (hu:OnGrid r s U f):
    (m*n + (k-2))*U.card≤ m*n*(c+(k-1)):=by
  have h:=sum_le_sum (s:=univ) (fun z _=>all_cells H hk hu z)
  have e:=sum_card_fiberwise_eq_card_filter U univ (fun j=>position m n (f j))
  simp only [mem_univ,filter_true_of_mem (fun _ _=>trivial : ∀j∈U, True)] at e
  rw [sum_add_distrib,←mul_sum,e,sum_const,sum_const,card_univ,Fintype.card_prod,
    ZMod.card,ZMod.card,smul_eq_mul,smul_eq_mul,←add_mul] at h
  exact h

theorem vol_tau [NeZero m] [NeZero n] (H:Law r s c (charge m n k)) (hk:2≤k)
    (hr:0<r) (hs:0<s):
    (m*n + (k-2))*tau r s≤m*n*(c+(k-1)):=by
  obtain ⟨f,hf⟩:=tau_spec hr hs
  have u:OnGrid r s univ f:=fun i _ j _ l _=>hf i j l
  simpa only [card_univ,Fintype.card_fin] using volume H hk u

end
end Torus.OrbitRay
