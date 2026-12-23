import TorusFiveDuoCount
namespace Torus.Mirror.Spin.Duo
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}

open Torus.Chord Polynomial
variable {D:Curve p}
local notation "P" => Polynomial (ZMod p)

variable {Q R U H:Polynomial (ZMod p)}
def mask (S:Finset F) : P := ∏ x∈S,(X-C x)

theorem mono (S:Finset F) : (mask S).Monic:=monic_prod_of_monic _ _ (fun x _=>monic_X_sub_C x)
theorem degree_mask (S:Finset F) : (mask S).natDegree=S.card:=by
  rw [mask,natDegree_prod_of_monic _ _ (fun x _=>monic_X_sub_C x)]
  simp

theorem mask_dvd (h:∀x∈S,eval x Q=0) : mask S∣Q:=by
  apply prod_dvd_of_coprime _ (fun x hx=>dvd_iff_isRoot.mpr (h x hx))
  intro x _ y _ n
  exact pairwise_coprime_X_sub_C (s:=id) Function.injective_id n

theorem all_mask : (X^p-X:P)=mask univ:=by
  have hp:=(Tree.prime p).one_lt
  have mon:(X^p-X:P).Monic:=(monic_X_pow p).sub_of_left (degree_lt_degree (by
    rw [natDegree_X,natDegree_X_pow];exact hp))
  apply eq_of_monic_of_dvd_of_natDegree_le (mono _) mon
  · apply mask_dvd
    intro x _
    simp [ZMod.pow_card]
  rw [degree_mask,card_univ,ZMod.card,natDegree_X_pow_sub_X hp]

theorem quotient (h:∀x∉S,eval x Q=0) (deg:Q.natDegree<p) :
    ∃H:P,mask S*Q=(X^p-X)*H ∧ H.natDegree≤S.card:=by
  have d:(X^p-X)∣mask S*Q:=by
    rw [all_mask]
    apply mask_dvd
    intro x _
    rw [eval_mul]
    by_cases w:x∈S
    · rw [mask,eval_prod,prod_eq_zero w (by simp),zero_mul]
    rw [h x w,mul_zero]
  obtain ⟨H,e⟩:=d
  refine ⟨H,e,?_⟩
  by_cases z:H=0
  · simp [z]
  have hp:=(Tree.prime p).one_lt
  have u:(mask S*Q).natDegree≤(mask S).natDegree+Q.natDegree:=natDegree_mul_le
  rw [e,natDegree_mul (X_pow_sub_X_ne_zero hp) z,natDegree_X_pow_sub_X hp,degree_mask] at u
  omega

#print axioms quotient

end
end Torus.Mirror.Spin.Duo
