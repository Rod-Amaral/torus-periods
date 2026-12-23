import TorusFiveArborMixMissed
namespace Torus.Mirror.Spin.Mixing
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z v w α β : ZMod p} {D:Curve p}

variable {f g:ZMod p→ZMod p} {q j:ℕ} {U R:ZMod p→Point}

def Big (m p:ℕ):Prop:=
  8<p ∧ ∃k:ℕ,2≤k ∧ p≤k^4 ∧ 2*((2*k^3+9+4*(2*m))*(2*m)^2+2)≤p

def Illuminates (f g:F→F) (S V:Finset F):Prop:=
  ∀v∈V,∃x∈S,∃y∈S,x≠y ∧ det (x,f x) (y,f y) (v,g v)=0

theorem reach (H:Arc (Parabola.graph f)) (K:Arc (Parabola.graph g))
    (N:f≠g) (P:Big m p) (L:p≤2*m*S.card):
    ∃V⊆regular f g,p≤2*V.card ∧ Illuminates f g S V:=by
  obtain ⟨A,k,X,Y,B⟩:=P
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
  refine ⟨V,U,by omega,?_⟩
  intro v I
  obtain ⟨_,x,J,y,M,R,D₁⟩:=mem_filter.mp I
  exact ⟨x,J,y,M,R,C.transfer _ _ _ D₁⟩

#print axioms reach

end
end Torus.Mirror.Spin.Mixing
