import TorusFiveArborOrbitRayMost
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

theorem Viewpoint.graph_cloud (P:Viewpoint S O W X₀) (H:Arc S) (L:∀i,U i∈S.erase O)
    (J:Function.Injective U):Cloud (fun i=>(coord W X₀ (U i)).1)
      (fun i=>(coord W X₀ (U i)).2):=by
  let t (i:I):=(coord W X₀ (U i)).1
  let z (i:I):=(coord W X₀ (U i)).2
  have B:Function.Injective t:=fun i j e=>J (P.frame.inject H P.mem P.hz (L i) (L j) e)
  refine ⟨B,?_⟩
  intro i j h k l e
  have X₁:i≠j:=(mem_erase.mp h).1.symm
  have Y:i≠k:=(mem_erase.mp l).1.symm
  let s:=Jet.slope t z i j
  let a:=z i-t i*s
  let F₁ (x:Pt):=1-X₀ x*s-W x*a
  have E:F₁≠0:=by
    intro W₁
    have Q:=congrFun W₁ O
    simp [F₁,P.frame.vanish] at Q
  have V:Shape 1 F₁:=by
    simpa only [mul_comm s,mul_comm a] using
      (((Shape.low 1 1).sub ((Shape.linear P.fx).scale s)).sub ((Shape.linear P.fw).scale a))
  have Z:=at_most_two H V E
  let D:=S.filter fun x=>F₁ x=0
  have R (u:I) (b:z i-z u=(t i-t u)*s):U u∈D:=by
    refine mem_filter.mpr ⟨(mem_erase.mp (L u)).2,?_⟩
    have T:z u-t u*s=a:=by unfold a;linear_combination -b
    have M:=P.hz _ (L u)
    rw [show F₁ (U u)=1-X₀ (U u)*s-W (U u)*a from rfl,←T]
    unfold t z coord
    dsimp
    field_simp
    ring
  have G:=R i (by ring)
  have G₁:=R j (by unfold s Jet.slope;rw [mul_div_cancel₀ _ (sub_ne_zero.mpr (B.ne X₁))])
  have G₂:=R k (by
    change Jet.slope t z i j=Jet.slope t z i k at e
    unfold s
    rw [e,Jet.slope,mul_div_cancel₀ _ (sub_ne_zero.mpr (B.ne Y))])
  by_contra v
  exact Z.not_gt (two_lt_card_iff.mpr ⟨U i,U j,U k,G,G₁,G₂,J.ne X₁,J.ne Y,J.ne v⟩)

end
end Torus.OrbitRay
