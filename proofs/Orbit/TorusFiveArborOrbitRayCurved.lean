import TorusFiveArborOrbitRayPullQuad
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

theorem curve_quadratic (H:Arc S) (N:S.card≤p+1) (L:4<S.card) (Z:Curved S 2)
    (O:Pt) (Y:O∈S):Nonempty (Quadratic S O):=by
  obtain ⟨F,Q₁,Q₂,V⟩:=Z
  obtain ⟨W,X₁,P⟩:=viewpoint H Y (d:=p+2-S.card) (by omega) (by omega)
  obtain ⟨u,M⟩:=card_pos.mp (show 0<(S.erase O).card by rw [card_erase_of_mem Y];omega)
  obtain ⟨s,g,E⟩:=P.slice Q₁ Q₂ (by omega) (P.hz u M)
  have J:=E.positive P H (by omega) V
  have U:=E.le
  have B₁:s≠2:=by
    rintro rfl
    have B₂:=V O Y
    rw [E.exact] at B₂
    norm_num [restore,sum_range_succ,binary,P.frame.vanish] at B₂
    apply E.nz
    ext i
    by_cases C:i=0
    · simp [C,B₂]
    rw [coeff_zero,coeff_eq_zero_of_natDegree_lt (by have:=E.size 2;omega)]
  have G:Slice 2 W X₁ F 1 g:=by rwa [show 1=s by omega]
  clear E B₁ U J
  let r:=(g 1).coeff 0
  let s:=(g 1).coeff 1
  let a:= -(g 0).coeff 2
  let b:= -(g 0).coeff 1
  let c:= -(g 0).coeff 0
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


end
end Torus.OrbitRay
