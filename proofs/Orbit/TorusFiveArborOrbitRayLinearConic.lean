import TorusFiveArborOrbitRayChartOverlap
namespace Torus.OrbitRay
open Finset Polynomial
open scoped Classical
noncomputable section
variable {R : Type} [CommRing R] {w v c : ℕ→R} {d s p a b n j r : ℕ}

variable [Fact p.Prime]
local notation "K" => ZMod p
local notation "Pt" => XY p
variable {F G W X₀:XY p→ZMod p} {O j₀ u v:XY p} {S:Finset (XY p)} {k h m:ℕ}
open ArcGap TangentProof Interp
variable {I:Type} [Fintype I] {U:I→XY p} {T:Tangents S d}
variable {f g:ℕ→(ZMod p)[X]} {A B:(ZMod p)[X]}

open Jet

theorem linear_conic (H:Arc S) (M:S.card≤p+1) (N:S.card+d=p+2) (R:129*d+128≤p):
    Curved S 2:=by
  obtain ⟨J,L,Q,E⟩:=linear_many H N (by omega) R
  have B:=card_le_card L
  have V:Arc J:=fun x h y k z r=>H x (L h) y (L k) z (L r)
  obtain ⟨O,Y⟩:=card_pos.mp (show 0<J.card by omega)
  obtain ⟨C⟩:=curve_quadratic V (by omega) (by omega) E O Y
  obtain ⟨A,U,⟨F₁,P₁,P₂,P₃⟩,C₁,T₁⟩:=full_chart C Y
  have X₁:S⊆A:=by
    by_contra v
    have D:Arc (S.erase O):=fun x h y k z r=>
      H x (mem_erase.mp h).2 y (mem_erase.mp k).2 z (mem_erase.mp r).2
    have W:¬S.erase O⊆A:=by
      intro G
      apply v
      intro x m
      by_cases Z:x=O
      · exact Z.symm ▸ U Y
      exact G (mem_erase.mpr ⟨Z,m⟩)
    have J₀:=card_erase_of_mem Y
    have S₀:=card_erase_of_mem (L Y)
    have P:=chart_overlap (B:=S.erase O) (by omega:2<p) C₁ (by simp [T₁])
      D (by omega) (by omega) W
    have G:J.erase O⊆A∩S.erase O:=fun _ e=>mem_inter.mpr
      ⟨U (mem_erase.mp e).2,erase_subset_erase _ L e⟩
    have :=card_le_card G
    omega
  exact ⟨F₁,P₁,P₂,fun x h=>P₃ x (X₁ h)⟩

theorem linear_enclose (H:Arc S) (M:S.card≤p+1) (N:S.card+d=p+2) (R:129*d+128≤p):
    ∃A:Finset (XY p),S⊆A ∧ Closed A:=by
  let V:Finset (Finset (XY p)):=univ.filter fun A=>Arc A ∧ S⊆A ∧ A.card≤p+1
  have B:S∈V:=mem_filter.mpr ⟨mem_univ _,H,Subset.rfl,M⟩
  obtain ⟨A,E,G⟩:=exists_max_image V card ⟨S,B⟩
  obtain ⟨W,Y,L⟩:=(mem_filter.mp E).2
  have I:=G _ B
  have T:∀Q:Finset (XY p),Arc Q → A⊆Q → Q.card≤p+1 → Q⊆A:=by
    intro Q U J Z
    have X:=G Q (mem_filter.mpr ⟨mem_univ _,U,Y.trans J,Z⟩)
    exact (eq_of_subset_of_card_le J X).symm.subset
  refine ⟨A,Y,W,L,?_,T⟩
  by_cases Z:A.card=p+1
  · have K₁:7≤p:=by omega
    exact (anchor_full K₁ W Z).all
  have C₁:Complete A:=by
    intro z F₁ Q
    have J:=T (insert z A) Q (subset_insert _ _) (by rw [card_insert_of_notMem F₁];omega)
    exact F₁ (J (mem_insert_self _ _))
  intro o U
  have D:=linear_conic W L (d:=p+2-A.card) (by omega) (by omega)
  obtain ⟨Q⟩:=curve_quadratic W L (by omega) D o U
  exact Q.chart W U C₁

end
end Torus.OrbitRay
