import TorusFiveArborOrbitRayRainLine
namespace Torus.Duplex.Ridge.Rain
open Finset Dawn
open scoped Classical Pointwise
noncomputable section
variable {K m n h k d q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q
variable {X Y:Finset (ZMod q)} {x y z g:ZMod q} {T:Finset (ZMod q×ZMod q)}


def ratio (X Y:Finset F) (z:F):Prop:=
  ∃a∈X,∃b∈X,∃c∈Y,∃d∈Y,c≠d ∧ a-b=z*(c-d)

theorem shift (u:F) (U:u≠0) (R:F→Prop) (Z:R 0)
    (H:∀x,R x→R (x+u)):∀x,R x:=by
  have E (n:ℕ):R (n*u):=by
    induction n with
    | zero=>simpa using Z
    | succ n ih=>simpa [add_mul] using H _ ih
  intro x
  simpa [U] using E (x/u).val

theorem absent (N:¬ratio X Y z):
    (X×ˢY).card=((X×ˢY).image (lin z)).card:=by
  symm
  apply card_image_of_injOn
  rintro ⟨a,b⟩ I ⟨u,v⟩ J E
  obtain ⟨A,B⟩:=mem_product.mp I
  obtain ⟨U,V⟩:=mem_product.mp J
  change a+z*b=u+z*v at E
  by_cases H:v=b
  · rw [H] at E
    exact Prod.ext (add_right_cancel E) H.symm
  exact False.elim (N ⟨a,A,u,U,v,V,b,B,H,by linear_combination E⟩)

theorem pivot (X Y:Finset F) (Z:0∈X) (N:1<X.card) (M:1<Y.card):
    ∃a∈X,∃b∈X,∃c∈Y,∃d∈Y,∃u∈X,∃v:F,c≠d ∧ a-b=v*(c-d) ∧
      min q (X.card*Y.card)≤2*((X×ˢY).image (lin (v+u))).card:=by
  obtain ⟨u,U,O⟩:=exists_mem_ne N 0
  obtain ⟨c,C,d,D,L⟩:=one_lt_card.mp M
  have Z₀:ratio X Y 0:=⟨0,Z,0,Z,c,C,d,D,L,by ring⟩
  by_cases R:∀x,ratio X Y x
  · obtain ⟨x,H⟩:=one_direction (X×ˢY) (by rw [card_product];exact Nat.mul_pos (by omega) (by omega))
    obtain ⟨a,A,b,B,c,C,d,D,E,V⟩:=R x
    rw [card_product] at H
    exact ⟨a,A,b,B,c,C,d,D,0,Z,x,E,V,by rwa [add_zero]⟩
  have H:∃x,ratio X Y x ∧ ¬ratio X Y (x+u):=by
    by_contra! h
    exact R (shift u O _ Z₀ h)
  obtain ⟨x,⟨a,A,b,B,c,C,d,D,E,V⟩,J⟩:=H
  refine ⟨a,A,b,B,c,C,d,D,u,U,x,E,V,?_⟩
  rw [←absent J,card_product]
  omega

end
end Torus.Duplex.Ridge.Rain
