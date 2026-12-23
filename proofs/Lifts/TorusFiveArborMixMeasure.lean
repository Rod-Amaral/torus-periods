import TorusFiveArborMixMain
namespace Torus.Mirror.Spin.Mixing
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z v w α β : ZMod p} {D:Curve p}

variable {f g:ZMod p→ℤ} {Q:Finset (ZMod p×ZMod p)}

def Avoid (D:Curve p) (S T:Finset F):Prop:=
  ∀v∈T,∀x∈S,∀y∈S,x≠y → ¬hit D x y v

theorem few (H:Avoid D S T) (I:v∈T):
    (S.filter (fun x=>flip D v x∈S)).card≤3:=by
  have K:S.filter (fun x=>flip D v x∈S)⊆insert v (univ.filter (fun t:F=>(t-v)^2=delta D v)):=by
    intro x X
    obtain ⟨U,W⟩:=mem_filter.mp X
    by_cases V:x=v
    · exact mem_insert.mpr (Or.inl V)
    have E:x=flip D v x:=by
      by_contra Z
      exact H _ I x U _ W Z (line_transfer D V)
    refine mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,?_⟩))
    have:=sub_ne_zero.mpr V
    rw [flip] at E
    field_simp at E
    linear_combination E
  exact (card_le_card K).trans ((card_insert_le _ _).trans (Nat.add_le_add_right
    (tangents _ _) 1))

theorem defect (H:Avoid D S T):
    ∑x∈S,∑v∈T,weight S (flip D v x)≤T.card*((3:ℤ)*p-S.card^2):=by
  rw [sum_comm,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro v I
  unfold weight
  rw [sum_sub_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,pow_two]
  exact sub_le_sub (mul_le_mul_of_nonneg_right (by exact_mod_cast few H I) (by positivity)) le_rfl

theorem measure (H:Avoid D S T) (P:2<p) (A:(exceptions D).card≤2) (L:∀z∈T,delta D z≠0)
    (X:2≤k) (Y:p≤k^4):
    ∃r:ℤ,r≤T.card*((3:ℤ)*p-S.card^2) ∧ r^2≤(S.card:ℤ)*
      ((2*(k:ℤ)^3+3)*T.card*(p*S.card*(p-S.card:ℤ))+4*(p:ℤ)^2*T.card^2):=by
  have E:=reflections (weight_sum S) (weight_size S) P A L X Y
  rw [weight_norm] at E
  refine ⟨_,defect H,(square S _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _=>sq_nonneg _)).trans E

#print axioms measure

end
end Torus.Mirror.Spin.Mixing
