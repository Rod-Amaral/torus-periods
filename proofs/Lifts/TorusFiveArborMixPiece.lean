import TorusFiveArborMixAffine
namespace Torus.Mirror.Spin.Mixing
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z v w α β : ZMod p} {D:Curve p}

variable {f g:ZMod p→ℤ} {Q:Finset (ZMod p×ZMod p)}

def score (D:Curve p) (T:Finset F) (f:F→ℤ) (y:F):ℤ:=
  ∑v∈pool D T y,∑x,f x*f (maps D y v (rev y x))

theorem piece (H:∑x,f x=0) (P:2<p) (U:∀z∈T,delta D z≠0)
    (X:2≤k) (Y:p≤k^4) (y:F):
    (score D T f y)^2≤(4*(k:ℤ)^2)*(pool D T y).card*(norm f)^2:=by
  rcases (pool D T y).eq_empty_or_nonempty with E|⟨v,I⟩
  · simp [score,E]
  have Z:delta D y≠0:=(mem_filter.mp I).2.1
  let g:=fun x=>∑w∈pool D T y,f (maps D y w x)
  have L:=affine H P Z (V:=pool D T y) (fun _ J=>(mem_filter.mp J).2.2.1) (fun _ J=>nonzero U J) X Y
  have B:=sum_mul_sq_le_sq_mul_sq univ f (fun x=>g (rev y x))
  rw [perm (rev_inj y) (fun x=>(g x)^2)] at B
  have E:score D T f y=∑x,f x*g (rev y x):=by
    unfold score g
    simp_rw [mul_sum]
    rw [sum_comm]
  rw [E]
  apply B.trans
  change norm f*_≤_
  refine (mul_le_mul_of_nonneg_left L (pos f)).trans_eq ?_
  ring

theorem upper_pool (U:∀z∈T,delta D z≠0):
    ∑y:F,(pool D T y).card≤T.card^2:=by
  let L:=fun v:F=>univ.filter (fun y=>delta D y≠0 ∧ v≠y ∧ flip D v y∈T)
  have E:∑y:F,(pool D T y).card=∑v∈T,(L v).card:=by
    unfold L pool
    simp_rw [card_filter]
    rw [sum_comm]
  rw [E,pow_two,←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro v I
  rw [←card_image_of_injective _ (flip_inj (U v I))]
  exact card_le_card (by
    intro w W
    obtain ⟨x,I,rfl⟩:=mem_image.mp W
    exact (mem_filter.mp I).2.2.2)

#print axioms piece

end
end Torus.Mirror.Spin.Mixing
