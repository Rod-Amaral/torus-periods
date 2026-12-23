import TorusFiveArborOrbitRayRainPivot
namespace Torus.Duplex.Ridge.Rain
open Finset Dawn
open scoped Classical Pointwise
noncomputable section
variable {K m n h k d q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q
variable {X Y:Finset (ZMod q)} {x y z g:ZMod q} {T:Finset (ZMod q×ZMod q)}


theorem frame (X Y W Z:Finset F) (C:0∈X) (L:1<X.card) (O:1∈Y)
    (S:∀a∈X,∀b∈Y,∀c∈Y,a*b*c∈W)
    (J:∀a∈W,∀b∈W,∀c∈W,∀d∈W,∀e∈W,∀f∈W,a-b+(c-d)+(e-f)∈Z):
    min q (X.card*Y.card)≤2*Z.card:=by
  by_cases K:1<Y.card
  · obtain ⟨a,A,b,B,c,I,d,D,u,U,v,N,R,H⟩:=pivot X Y C L K
    apply H.trans
    apply Nat.mul_le_mul_left
    apply card_le_card_of_injOn (fun s=>(c-d)*s)
    · intro s P
      obtain ⟨⟨x,y⟩,Y,rfl⟩:=mem_image.mp P
      obtain ⟨G,Q⟩:=mem_product.mp Y
      have E:(c-d)*lin (v+u) (x,y)=x*c*1-x*d*1+(a*y*1-b*y*1)+(u*c*y-u*d*y):=by
        unfold lin
        dsimp
        linear_combination -y*R
      change (c-d)*lin (v+u) (x,y)∈Z
      rw [E]
      exact J _ (S x G c I 1 O) _ (S x G d D 1 O) _ (S a A y Q 1 O)
        _ (S b B y Q 1 O) _ (S u U c I y Q) _ (S u U d D y Q)
    exact fun _ _ _ _ E=>mul_left_cancel₀ (sub_ne_zero.mpr N) E
  have P:X⊆Z:=by
    intro x I
    have H:=S 0 C 1 O 1 O
    simpa using J _ (S x I 1 O 1 O) _ H _ H _ H _ H _ H
  exact (min_le_right _ _).trans ((Nat.mul_le_mul (card_le_card P)
    (show Y.card≤2 by omega)).trans (mul_comm _ _).le)

end
end Torus.Duplex.Ridge.Rain
