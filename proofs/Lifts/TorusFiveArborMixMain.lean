import TorusFiveArborMixSingle
namespace Torus.Mirror.Spin.Mixing
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z v w α β : ZMod p} {D:Curve p}

variable {f g:ZMod p→ℤ} {Q:Finset (ZMod p×ZMod p)}

theorem reflections (H:∑x,f x=0) (U:∀x,|f x|≤p)
    (P:2<p) (A:(exceptions D).card≤2) (L:∀z∈T,delta D z≠0)
    (X:2≤k) (Y:p≤k^4):
    ∑x,(∑v∈T,f (flip D v x))^2≤
      (2*(k:ℤ)^3+3)*T.card*norm f+4*(p:ℤ)^2*T.card^2:=by
  have E:∑x,(∑v∈T,f (flip D v x))^2=∑v∈T,∑w∈T,pair D f v w:=by
    rw [rearrange (fun v x=>f (flip D v x)),sum_product]
    exact sum_congr rfl fun v I=>sum_congr rfl fun w _=>(dot (L v I) f w).symm
  rw [E]
  apply (sum_le_sum (fun _ I=>single U A L I)).trans
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,reorder]
  apply (add_le_add (add_le_add (total H P L X Y) le_rfl) le_rfl).trans_eq
  ring

def weight (S:Finset F) (x:F):ℤ:=(if x∈S then (p:ℤ) else 0)-(S.card:ℤ)

theorem weight_sum (S:Finset F):∑x,weight S x=0:=by
  simp only [weight,sum_sub_distrib,←sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  ring

theorem upper (S:Finset F):S.card≤p:=(card_le_univ _).trans_eq (ZMod.card _)

theorem weight_size (S:Finset F) (x:F):|weight S x|≤p:=by
  have:=upper S
  unfold weight
  rw [abs_le]
  split <;>omega

theorem weight_norm (S:Finset F):norm (weight S)=(p:ℤ)*S.card*(p-S.card:ℤ):=by
  have E (x:F):(weight S x)^2=(if x∈S then (p:ℤ)^2-2*p*S.card else 0)+(S.card:ℤ)^2:=by
    unfold weight
    split <;>ring
  unfold norm
  simp only [E,sum_add_distrib,←sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  ring

#print axioms reflections

end
end Torus.Mirror.Spin.Mixing
