import TorusFiveArborOrbitRayQuadratic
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

structure Closed (S:Finset (XY p)):Prop where
  arc : Arc S
  hi : S.card≤p+1
  all : ∀O∈S,∃C:Chart S,C.O=O
  close : ∀B:Finset (XY p),Arc B → S⊆B → B.card≤p+1 → B⊆S

theorem limit_mono (D:d≤n):limit d≤limit n:=by
  unfold limit budget
  gcongr

theorem enclose (H:Arc S) (M:S.card≤p+1) (N:S.card+d=p+2) (R:limit d<S.card):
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
  · have K₁:7≤p:=by unfold limit at R;omega
    exact (anchor_full K₁ W Z).all
  have C₁:Complete A:=by
    intro z F₁ Q
    have J:=T (insert z A) Q (subset_insert _ _) (by rw [card_insert_of_notMem F₁];omega)
    exact F₁ (J (mem_insert_self _ _))
  intro o U
  have J:=limit_mono (show p+2-A.card≤d by omega)
  obtain ⟨Q⟩:=quadratic W (d:=p+2-A.card) (by omega) (by omega) (by omega) o U
  exact Q.chart W U C₁

end
end Torus.OrbitRay
