import TorusFivePivotSpan
namespace Torus.Mirror.Pivot
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}

open Torus.Mirror.Spin
variable {D:Curve p}

theorem scale (nz:Spin.delta D y≠0) (big:4≤V.card) (ny:∀t∈V,t≠y)
    (useful:∀t∈V,Spin.delta D t≠0 ∧ Spin.delta D (Spin.flip D t y)≠0 ∧
        loss S (Spin.flip D t)≤e ∧ loss S (Spin.flip D (Spin.flip D t y))≤e)
    (wide:2*p<k*V.card) (sq:k^2≤p) (room:512*(2*e+2)<S.card) :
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
  have rich:p<(V.image (slope D y)).card^2:=by
    by_contra! h
    have := Nat.mul_le_mul sq h
    rw [←mul_pow] at this
    exact (Nat.pow_lt_pow_left w (by decide:2≠0)).not_ge (by rw [pow_two p]; exact this)
  apply span (rev_inj y) n _ (independence nz big ny) rich room
  intro t ht
  obtain ⟨u,_,l,r⟩:=useful t ht
  exact pair_lin u (ny t ht) l r

#print axioms scale

end
end Torus.Mirror.Pivot
