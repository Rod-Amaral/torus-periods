import TorusFiveSpinCubic
import TorusFiveSpinPair
namespace Torus.Mirror.Spin
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}

variable {D:Curve p}

theorem independence (nz:delta D y≠0) (big:4≤V.card) (ny:∀t∈V,t≠y) :
    ∃u∈V,∃v∈V,∃w∈V,
      (slope D y v-slope D y u)*(offset D y w-offset D y u)≠
      (slope D y w-slope D y u)*(offset D y v-offset D y u) := by
  obtain ⟨u,hu⟩:=card_pos.mp (by omega:0<V.card)
  have ex:∃v∈V,slope D y v≠slope D y u:=by
    by_contra! h
    have t:=fiber D y (slope D y u) V
    rw [filter_true_of_mem h] at t
    omega
  obtain ⟨v,hv,diff⟩:=ex
  refine ⟨u,hu,v,hv,?_⟩
  by_contra! g
  let r:=(offset D y v-offset D y u)/(slope D y v-slope D y u)
  apply no_flat nz big ny r (offset D y u-r*slope D y u)
  intro w hw
  have:=sub_ne_zero.mpr diff
  unfold r
  field_simp
  linear_combination g w hw

theorem scale (nz:delta D y≠0) (big:4≤V.card) (ny:∀t∈V,t≠y)
    (useful:∀t∈V,delta D t≠0 ∧ delta D (flip D t y)≠0 ∧
        loss S (flip D t)≤e ∧ loss S (flip D (flip D t y))≤e)
    (wide:2*p<k*V.card) (hd:p≤d*S.card) (room:4*d*(k*(4*(12*(2*e+2))))<p) :
    3*p<4*S.card := by
  have n (t:F) (ht:t∈V) : slope D y t≠0:=by
    obtain ⟨_,u,_⟩:=useful t ht
    have z:=delta_flip D (ny t ht)
    intro eq
    rw [slope,neg_eq_zero] at eq
    rw [eq,mul_zero] at z
    exact mul_ne_zero u (pow_ne_zero _ (sub_ne_zero.mpr (ny t ht))) z
  have w:p<k*(V.image (slope D y)).card:=by
    nlinarith only [wide,Nat.mul_le_mul_left k (coverage D y V)]
  apply span (rev_inj y) n _ (independence nz big ny) w (by omega) hd room
  intro t ht
  obtain ⟨u,_,l,r⟩:=useful t ht
  exact pair_lin u (ny t ht) l r

#print axioms scale
end
end Torus.Mirror.Spin
