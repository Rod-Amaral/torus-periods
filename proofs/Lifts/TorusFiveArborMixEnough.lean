import TorusFiveArborMixForce
namespace Torus.Mirror.Spin.Mixing
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z v w α β : ZMod p} {D:Curve p}

variable {f g:ZMod p→ZMod p} {q j:ℕ} {U R:ZMod p→Point}

open Torus.TwoRows
variable {c s l:ℕ}

def cost (k d:ℕ):ℕ:=(2*k^3+9+4*d)*d^2+2

def Enough (p m l:ℕ):Prop:=
  8<p ∧ ∃k:ℕ,2≤k ∧ p≤k^4 ∧ 2*(cost k (2*m)+l)≤p

theorem reach_cost (H:Arc (Parabola.graph f)) (K:Arc (Parabola.graph g))
    (N:f≠g) (P:8<p) (X:2≤k) (Y:p≤k^4) (L:p≤d*S.card):
    ∃V⊆regular f g,p≤V.card+cost k d ∧ Illuminates f g S V:=by
  obtain ⟨D,C⟩:=chart (by omega) H K
  let V:=(regular f g).filter (fun v=>∃x∈S,∃y∈S,x≠y ∧ hit D x y v)
  let T:=regular f g \ V
  have E:Avoid D S T:=by
    intro v I x J y M R U
    obtain ⟨W,Z⟩:=mem_sdiff.mp I
    exact Z (mem_filter.mpr ⟨W,x,J,y,M,R,U⟩)
  have Z (v:F) (I:v∈T):delta D v≠0:=(C.regular v).mpr (mem_regular.mp (mem_sdiff.mp I).1)
  have G:=missed E (by omega) (C.few N) Z X Y L
  have O:=C.size N
  have U:V⊆regular f g:=filter_subset _ _
  have W:T.card=(regular f g).card-V.card:=card_sdiff_of_subset U
  refine ⟨V,U,by unfold cost;omega,?_⟩
  intro v I
  obtain ⟨_,x,J,y,M,R,D₁⟩:=mem_filter.mp I
  exact ⟨x,J,y,M,R,C.transfer _ _ _ D₁⟩


theorem part (H:Arc (Parabola.graph f)) (K:Arc (Parabola.graph g))
    (N:f≠g) (P:Enough p m l) (L:p≤2*m*S.card) (M:p≤T.card+l):
    ∃V⊆T,p≤2*V.card ∧ V⊆regular f g ∧ Illuminates f g S V:=by
  obtain ⟨G,k,X,Y,B⟩:=P
  obtain ⟨W,F₁,C,A⟩:=reach_cost H K N G X Y L
  have:=card_union_add_card_inter W T
  have:=upper (W∪T)
  exact ⟨W∩T,inter_subset_right,by omega,inter_subset_left.trans F₁,fun _ I=>A _ (mem_inter.mp I).1⟩

omit [Fact p.Prime] in
theorem enough (H:Big m p):Enough p m 0:=by
  simpa only [Big,Enough,cost,add_zero] using H

#print axioms part

end
end Torus.Mirror.Spin.Mixing
