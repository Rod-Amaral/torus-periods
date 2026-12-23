import TorusFiveArborSumLayers
namespace Torus.Compression.Sums
open Finset
open scoped Classical Pointwise
variable {p a b k t u v w q h r m n D:ℕ} [Fact p.Prime]
variable {X Y Z:Finset (ZMod p)} {f g l:ZMod p→ℕ}

def Cost (X Y Z:Finset (ZMod p)) (f g l:ZMod p→ℕ) (m u:ℕ):Prop:=
   ∀x∈X,∀y∈Y,∀z∈Z,x+y+z=0 → 2*m≤f x+g y+l z+u

theorem Cost.turn (J:Cost X Y Z f g l m u):Cost Y Z X g l f m u:=by
  intro y B z C x A E
  have:=J x A y B z C (by linear_combination E)
  omega

theorem Cost.cut (J:Cost X Y Z f g l m u) (H:0<h) (K:h≤Z.card)
    (T:t≤X.card) (R:t≤Y.card) (Q:t+h+p≤X.card+Y.card+Z.card):
    t*(2*m)≤(∑x∈X,f x)+(∑y∈Y,g y)+t*((∑z∈Z,l z)/h+u):=by
  let d:=(∑z∈Z,l z)/h
  let W:=Z.filter fun z=>l z≤d
  have L:Z.card<W.card+h:=trim Z l H
  have P:t*(2*m-(d+u))≤(∑x∈X,f x)+(∑y∈Y,g y):=by
    apply layers_cost T R (Z:=W) (card_pos.mp (by omega)) (by omega)
    intro x A y B z C E
    obtain ⟨V,F⟩:=mem_filter.mp C
    have:=J x A y B z V E
    omega
  rw [Nat.mul_sub] at P
  change _≤_+t*(d+u)
  omega

theorem Cost.small (J:Cost X Y Z f g l m u) (M:p*u≤m) (N:Z.Nonempty)
    (L:∀z∈Z,l z≤m) (B:Z.card+p≤X.card+Y.card):
    (X.card+Y.card+Z.card)*m≤(p+1)*m+(∑x∈X,f x)+(∑y∈Y,g y)+(∑z∈Z,l z):=by
  have U:=card_le_univ X
  have V:=card_le_univ Y
  rw [ZMod.card] at U V
  let t:=X.card+Y.card-p
  have e:X.card+Y.card=t+p:=by omega
  have K:=J.cut (card_pos.mpr N) le_rfl (t:=t) (by omega) (by omega) (by omega)
  let d:=(∑z∈Z,l z)/Z.card
  have T:Z.card*d≤∑z∈Z,l z:=Nat.mul_div_le _ _
  have E:(∑z∈Z,l z)≤Z.card*m:=by
    simpa using sum_le_sum L
  have D:d≤m:=Nat.le_of_mul_le_mul_left (T.trans E) (card_pos.mpr N)
  have F:t*u≤m:=(Nat.mul_le_mul_right u (show t≤p by omega)).trans M
  change t*(2*m)≤_+t*(d+u) at K
  rw [e]
  have J₁:=Nat.mul_le_mul_right (m-d) (show Z.card≤t by omega)
  have R₁:=Nat.sub_add_cancel D
  nlinarith [congrArg (fun x=>Z.card*x) R₁,congrArg (fun x=>t*x) R₁]

#print axioms Cost.cut
#print axioms Cost.small

end Torus.Compression.Sums
