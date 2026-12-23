import TorusFiveArborOrbitRayCompact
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

theorem compact_quadratic (H:Arc S) (N:S.card+d=p+2) (D:0<d) (R:cutoff d<S.card) (O:Pt)
    (Y:O∈S):Nonempty (Quadratic S O):=by
  obtain ⟨F,_,_,V,C₁⟩:=compact_conic H N D R
  obtain ⟨W,X₁,g,P,G⟩:=C₁ O Y
  let r:=(g 1).coeff 0
  let s:=(g 1).coeff 1
  let a:= -(g 0).coeff 2
  let b:= -(g 0).coeff 1
  let c:= -(g 0).coeff 0
  have L:4<S.card:=by unfold cutoff at R;omega
  have B (u:Pt) (U:u∈S):r*W u+s*X₁ u=a*X₁ u^2+b*X₁ u*W u+c*W u^2:=by
    have Q:=V u U
    rw [G.pair] at Q
    simp only [binary,show 2-1=1 by rfl,sum_range_succ,sum_range_zero] at Q
    unfold r s a b c
    norm_num at Q
    linear_combination Q
  by_cases E:r≠0
  · exact reparameterize H L P.frame P.fw P.fx r s a b c E B
  have A:s≠0:=by
    intro J
    apply G.nz
    ext i
    by_cases U:i≤1
    · interval_cases i <;>simp [show (g 1).coeff 0=0 from not_ne_iff.mp E,
        show (g 1).coeff 1=0 from J]
    rw [coeff_zero,coeff_eq_zero_of_natDegree_lt (by have:=G.size 1;omega)]
  apply reparameterize H L P.frame.swap P.fx P.fw s r c b a A
  intro u U
  linear_combination B u U

theorem cutoff_mono (D:d≤n):cutoff d≤cutoff n:=by
  unfold cutoff
  gcongr

theorem compact_enclose (H:Arc S) (M:S.card≤p+1) (N:S.card+d=p+2) (R:cutoff d<S.card):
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
  · have K₁:7≤p:=by unfold cutoff at R;omega
    exact (anchor_full K₁ W Z).all
  have C₁:Complete A:=by
    intro z F₁ Q
    have J:=T (insert z A) Q (subset_insert _ _) (by rw [card_insert_of_notMem F₁];omega)
    exact F₁ (J (mem_insert_self _ _))
  intro o U
  have J:=cutoff_mono (show p+2-A.card≤d by omega)
  obtain ⟨Q⟩:=compact_quadratic W (d:=p+2-A.card) (by omega) (by omega) (by omega) o U
  exact Q.chart W U C₁

end
end Torus.OrbitRay
