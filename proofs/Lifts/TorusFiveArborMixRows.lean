import TorusFiveArborMixEstimate
namespace Torus.Mirror.Spin.Mixing
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z v w α β : ZMod p} {D:Curve p}

variable {f g:ZMod p→ℤ} {Q:Finset (ZMod p×ZMod p)}

def maps (D:Curve p) (y v:F):F→F:=lin (slope D y v) (offset D y v)

theorem row (f:F→ℤ) (L:slope D y v≠0) (G:slope D y w≠0):
    ∑x,f (maps D y v x)*f (maps D y w x)=correlation f (changeOf D y (v,w)):=by
  let i:=changeOf D y (v,w)
  have E: i.1≠0 ∧ slope D y w=i.1*slope D y v ∧ offset D y w=i.1*offset D y v+i.2:=
    specification L G rfl
  change _=∑x,f x*f (lin i.1 i.2 x)
  rw [←perm (g:=maps D y v) (lin_inj L _) (fun x=>f x*f (lin i.1 i.2 x))]
  apply sum_congr rfl
  intro x _
  have K:maps D y w x=lin i.1 i.2 (maps D y v x):=by
    unfold maps lin
    rw [E.2.1,E.2.2]
    ring
  rw [K]

theorem rearrange (g:F→F→ℤ) (V:Finset F):
    ∑x,(∑v∈V,g v x)^2=∑i∈V×ˢV,∑x,g i.1 x*g i.2 x:=by
  rw [sum_comm (s:=V×ˢV)]
  exact sum_congr rfl fun x _=>by rw [pow_two,sum_mul_sum,sum_product]

theorem rows (f:F→ℤ) (L:∀x∈V,slope D y x≠0):
    ∑x,(∑v∈V,f (maps D y v x))^2=∑i∈V×ˢV,correlation f (changeOf D y i):=by
  rw [rearrange (fun v x=>f (maps D y v x))]
  apply sum_congr rfl
  intro i I
  obtain ⟨A,B⟩:=mem_product.mp I
  exact row f (L _ A) (L _ B)

theorem parallel (f:F→ℤ) (L:∀x∈V,slope D y x≠0)
    (J:Q⊆V×ˢV) (B:∀i∈Q,slope D y i.2=slope D y i.1):
    ∑i∈Q,correlation f (changeOf D y i)≤V.card*(2:ℤ)*norm f:=by
  have K:(Q.card:ℤ)≤V.card*(2:ℤ):=by exact_mod_cast repeated J B
  apply le_trans _ (mul_le_mul_of_nonneg_right K (pos f))
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro i I
  obtain ⟨A,R⟩:=mem_product.mp (J I)
  exact mass _ (lin_inj (div_ne_zero (L _ R) (L _ A)) _) _

#print axioms rows

end
end Torus.Mirror.Spin.Mixing
