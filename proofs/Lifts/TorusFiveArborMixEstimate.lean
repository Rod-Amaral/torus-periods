import TorusFiveArborMixSecond
namespace Torus.Mirror.Spin.Mixing
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z v w α β : ZMod p} {D:Curve p}

variable {f g:ZMod p→ℤ} {Q:Finset (ZMod p×ZMod p)}

theorem estimate (H:∑x,f x=0) (P:2<p) (N:delta D y≠0)
    (U:∀x∈V,x≠y) (L:∀x∈V,slope D y x≠0)
    (J:Q⊆V×ˢV) (B:∀i∈Q,slope D y i.2≠slope D y i.1):
    ∑i∈Q,(correlation f (changeOf D y i))^2≤12*(p*(norm f)^2):=by
  rw [←second H,←sum_fiberwise Q (changeOf D y),mul_sum]
  apply sum_le_sum
  rintro ⟨a,b⟩ _
  let S:=Q.filter (fun i=>changeOf D y i=(a,b))
  have M:S.card≤12:=by
    rcases S.eq_empty_or_nonempty with E|⟨j,K⟩
    · simp [E]
    obtain ⟨A,R⟩:=mem_filter.mp K
    have I:=mem_product.mp (J A)
    have G:=specification (L _ I.1) (L _ I.2) R
    apply twelve P N (α:=a) (β:=b) (V:=V) _ U L ((filter_subset _ _).trans J)
      (fun i F₁=>(mem_filter.mp F₁).2)
    intro E
    apply B j A
    rw [G.2.1,E,one_mul]
  calc
    _ = ∑ _∈S,(correlation f (a,b))^2:=sum_congr rfl fun i I=>by rw [(mem_filter.mp I).2]
    _ ≤ _:=by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast M) (sq_nonneg _)

theorem limit (H:∑x,f x=0) (P:2<p) (N:delta D y≠0)
    (U:∀x∈V,x≠y) (L:∀x∈V,slope D y x≠0)
    (J:Q⊆V×ˢV) (B:∀i∈Q,slope D y i.2≠slope D y i.1)
    (Z:12*p≤u^2):
    ∑i∈Q,correlation f (changeOf D y i)≤V.card*(u:ℤ)*norm f:=by
  have K:(Q.card:ℤ)≤(V.card:ℤ)^2:=by
    exact_mod_cast (card_le_card J).trans_eq (by rw [card_product,pow_two])
  have R:(12:ℤ)*p≤(u:ℤ)^2:=by exact_mod_cast Z
  have A:0≤norm f:=pos f
  have T:=square Q (fun i=>correlation f (changeOf D y i))
  have M:(∑i∈Q,correlation f (changeOf D y i))^2≤(V.card*(u:ℤ)*norm f)^2:=by
    apply T.trans
    have W:=estimate H P N U L J B
    rw [←mul_assoc] at W
    rw [mul_pow,mul_pow, mul_assoc]
    exact mul_le_mul K (W.trans (mul_le_mul_of_nonneg_right R (sq_nonneg _)))
      (sum_nonneg fun _ _=>sq_nonneg _) (sq_nonneg _)
  exact le_of_sq_le_sq M (by positivity)

#print axioms limit

end
end Torus.Mirror.Spin.Mixing
