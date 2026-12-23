import TorusFiveArborOrbitRayReframe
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

theorem reparameterize (H:Arc S) (L:4<S.card) (P:Frame O W X₀) (D:Form W) (M:Form X₀)
    (r s a b c:K) (R:r≠0)
    (Z:∀u∈S,r*W u+s*X₀ u=a*X₀ u^2+b*X₀ u*W u+c*W u^2):
    Nonempty (Quadratic S O):=by
  let V (u:Pt):=r*W u+s*X₀ u
  let e:=r⁻¹
  let k:= -s/r
  have E (u:Pt):W u=e*V u+k*X₀ u:=by
    unfold V e k;field_simp;ring
  have D₁:Form V:=(((Shape.linear D).scale r).add ((Shape.linear M).scale s)).affine
  have T:Frame O V X₀:=by
    refine ⟨⟨by simp [V,P.vanish],P.vanish.2⟩,?_⟩
    intro f F₁
    obtain ⟨x,y,Q⟩:=P.expand f F₁
    exact ⟨x*e,x*k+y,fun u=>by rw [Q u,E u];ring⟩
  apply reframe H L T D₁ M (a+b*k+c*k^2) (b*e+2*c*e*k) (c*e^2)
  intro x X₁
  have Q:V x=a*X₀ x^2+b*X₀ x*W x+c*W x^2:=Z x X₁
  rw [E x] at Q
  linear_combination Q

theorem quadratic (H:Arc S) (N:S.card+d=p+2) (D:0<d) (R:limit d<S.card) (O:Pt)
    (Y:O∈S):Nonempty (Quadratic S O):=by
  obtain ⟨F,_,_,V,C₁⟩:=conic H N D R
  obtain ⟨W,X₁,g,P,G⟩:=C₁ O Y
  let r:=(g 1).coeff 0
  let s:=(g 1).coeff 1
  let a:= -(g 0).coeff 2
  let b:= -(g 0).coeff 1
  let c:= -(g 0).coeff 0
  have L:4<S.card:=by unfold limit at R;omega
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
