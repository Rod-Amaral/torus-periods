import TorusFiveArborOrbitRayJetTwo

namespace Torus.OrbitRay.Jet
open Finset MvPolynomial
open scoped Classical
noncomputable section

variable {K:Type} [Field K] {F G H:Plane K} {u v w:Power} {m n d e:ℕ}

open Module

variable {D:Derivation K (Plane K) (Plane K)} {x y:Bool→K}
  {I:Type} [Fintype I] {w₀:I→Bool→K} {p r s:ℕ}

theorem finite_bezout (pF:Prime F) (dv:¬F∣G) (S:Finset (Bool→K))
    (X:∀i∈S,eval i F=0) (Y:∀i∈S,eval i G=0):
    S.card≤F.totalDegree*G.totalDegree:=by
  rw [←Fintype.card_coe]
  exact bezout pF dv (w₀:=fun i:↥S=>i.val) Subtype.val_injective
    (fun i=>X _ i.property) (fun i=>Y _ i.property)

theorem flow_bound [CharP K p] (fixed:∀z:K,z^p=z) (pF:Prime F)
    (lo:2<F.totalDegree) (hi:F.totalDegree*2<p)
    (S:Finset (Bool→K)) (X:∀i∈S,eval i F=0):
    S.card≤F.totalDegree*(64+32*F.totalDegree) ∨
    S.card*5≤F.totalDegree*(62+31*F.totalDegree+p*2):=by
  obtain ⟨b,B⟩:=has_partial (p:=p) pF.ne_zero (by omega) (by omega)
  let T:=S.filter fun i=>eval i (pderiv b F)≠0
  have E:T⊆S:=filter_subset _ _
  have J:¬F∣pderiv b F:=by
    intro x
    have :=deg_dvd B x
    have :=partial_degree b F
    omega
  have U:(S\T).card≤F.totalDegree*F.totalDegree:=by
    have A:=finite_bezout pF J (S\T) (fun i h=>X i (mem_sdiff.mp h).1)
      (fun i h=>by_contra fun e=>(mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,e⟩))
    exact A.trans (Nat.mul_le_mul_left _ ((partial_degree b F).trans (Nat.sub_le ..)))
  have P:=card_sdiff_add_card_eq_card E
  by_cases L:T.card≤F.totalDegree*(64+31*F.totalDegree)
  · left
    rw [show F.totalDegree*(64+32*F.totalDegree)=F.totalDegree*(64+31*F.totalDegree)+
      F.totalDegree*F.totalDegree by ring]
    omega
  right
  have Z:ManyPoints F (fun i:↥T=>i.val) p:=
    ⟨by omega,pF,lo,hi,Subtype.val_injective,fun i=>X _ (E i.property),
      fun i=>lead_regular F b (mem_filter.mp i.property).2,by rw [Fintype.card_coe];omega⟩
  have K₁:=many_bound Z fixed
  rw [Fintype.card_coe] at K₁
  rw [show F.totalDegree*(62+31*F.totalDegree+p*2)=F.totalDegree*(62+26*F.totalDegree+p*2)
    +5*(F.totalDegree*F.totalDegree) by ring]
  omega

theorem small_component [CharP K p] (fixed:∀z:K,z^p=z) (pF:Prime F)
    (hi:F.totalDegree*2<p) (S:Finset (Bool→K)) (X:∀i∈S,eval i F=0)
    (Y:F.totalDegree*n≤2*S.card) (H₁:128+64*F.totalDegree<n)
    (H₂:124+62*F.totalDegree+4*p<5*n):
    F.totalDegree≤2:=by
  by_contra! h
  rcases flow_bound fixed pF h hi S X with E|E
  · have V:=Nat.mul_lt_mul_of_pos_left H₁ (show 0<F.totalDegree by omega)
    rw [show F.totalDegree*(128+64*F.totalDegree)=2*(F.totalDegree*(64+32*F.totalDegree))
      by ring] at V
    omega
  have V:=Nat.mul_lt_mul_of_pos_left H₂ (show 0<F.totalDegree by omega)
  rw [show F.totalDegree*(124+62*F.totalDegree+4*p)=
    2*(F.totalDegree*(62+31*F.totalDegree+p*2)) by ring,mul_left_comm _ 5] at V
  omega

end
end Torus.OrbitRay.Jet
