import TorusFiveArborWordMass
namespace Torus.Compression.Sums
open Finset
open scoped Classical Pointwise
variable {p a b c k t q h r m n d:ℕ} [Fact p.Prime]
variable {A B C:Finset (Word p k)} {x y z v:Word p k} {i j:Fin k} {α β γ:ZMod p}

def last (p k:ℕ):Word p k:=fun _=>-1

def Avoid (A B C:Finset (Word p k)):Prop:=
  ∀x∈A,∀y∈B,∀z∈C,x+y+z≠last p k

theorem floor (L:α+β+γ= -1):p≤α.val+β.val+γ.val+1:=by
  apply Nat.le_of_dvd (by omega)
  rw [←ZMod.natCast_eq_zero_iff]
  push_cast
  simp [L]

theorem fill {X Y Z:Finset (ZMod p)} (U:α.val<X.card) (V:β.val<Y.card)
    (W:γ.val<Z.card) (L:α+β+γ= -1):
    ∃a∈X,∃b∈Y,∃c∈Z,a+b+c= -1:=by
  by_contra! R
  let T:=Z.image (fun z=>z+1)
  have D:T.card=Z.card:=card_image_of_injective _ (fun _ _ E=>add_right_cancel E)
  have K:X.card+Y.card+T.card≤p+1:=by
    apply sparse (card_pos.mp (by omega)) (card_pos.mp (by omega)) (card_pos.mp (by omega))
    intro a A b B c C E
    obtain ⟨z,H,rfl⟩:=mem_image.mp C
    exact R a A b B z H (by linear_combination E)
  have:=floor L
  omega

theorem Avoid.pack (D:Axis v i) (H:Avoid A B C):
    Avoid (Sums.pack A v i) (Sums.pack B v i) (Sums.pack C v i):=by
  intro x X y Y z Z E
  have K:x i+y i+z i= -1:=congrFun E i
  obtain ⟨a,P,b,Q,c,R,L⟩:=fill (D.missing X) (D.missing Y) (D.missing Z) K
  apply H _ (mem_row.mp P) _ (mem_row.mp Q) _ (mem_row.mp R)
  funext j
  have W:x j+y j+z j= -1:=congrFun E j
  change atDigit v i x a j+atDigit v i y b j+atDigit v i z c j= -1
  simp only [atDigit]
  linear_combination W+(v j)*L-(v j)*K

#print axioms Avoid.pack

end Torus.Compression.Sums
