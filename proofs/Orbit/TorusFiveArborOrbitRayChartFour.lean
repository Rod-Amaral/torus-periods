import TorusFiveArborOrbitRayLarge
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

variable {R₀ T₀:Finset (XY p)}

theorem chart_quadratic (C:Chart S) (L:Form F):
    ∃P:K→K,Deg 2 P ∧ ∀x∈S,x≠C.O→F x=C.W x*P (C.param x):=by
  obtain ⟨a,b,c,E⟩:=C.span _ L
  have B:Deg 2 (fun x:K=>x):=⟨X,by simp,by simp⟩
  refine ⟨_,((constDeg 2 a).add (B.scale b)).add ((varDeg.mul varDeg).scale c),?_⟩
  intro x H D
  rw [E,C.valX x H D,C.valY x H D];ring

theorem chart_four (C:Chart S) (Q:Quadratic R₀ O)
    (H:C.O∉R₀) (L:4<(S∩R₀).card):
    ∀x∈S,x≠C.O→Q.on x:=by
  obtain ⟨P₀,P₁,P₂⟩:=chart_quadratic C Q.wform
  obtain ⟨U₀,U₁,U₂⟩:=chart_quadratic C Q.xform
  obtain ⟨V₀,V₁,V₂⟩:=chart_quadratic C (F:=fun _=>1) ⟨0,0,1,by simp⟩
  let D (t:K):=P₀ t*V₀ t-
    (Q.a*(U₀ t*U₀ t)+Q.b*(U₀ t*P₀ t)+Q.c*(P₀ t*P₀ t))
  have J:Deg 4 D:=(P₁.mul V₁).sub ((((U₁.mul U₁).scale Q.a).add
    ((U₁.mul P₁).scale Q.b)).add ((P₁.mul P₁).scale Q.c))
  have B (x) (M:x∈S) (N:x≠C.O):Q.on x ↔ D (C.param x)=0:=by
    have V:=V₂ x M N
    unfold Quadratic.on Surface
    rw [P₂ x M N,U₂ x M N]
    constructor
    · intro Z
      apply mul_left_cancel₀ (pow_ne_zero 2 (C.nz x M N))
      unfold D
      linear_combination Z-C.W x*P₀ (C.param x)*V
    intro Z
    unfold D at Z
    linear_combination (C.W x)^2*Z+C.W x*P₀ (C.param x)*V
  have M (x) (h:x∈S∩R₀):x≠C.O:=fun e=>H (e ▸ (mem_inter.mp h).2)
  have Z:=J.ext (constDeg 4 0) (t:=C.param)
    (fun x h y k=>C.inj x (mem_inter.mp h).1 (M x h) y (mem_inter.mp k).1 (M y k)) L
    (fun x h=>(B x (mem_inter.mp h).1 (M x h)).mp (Q.eq x (mem_inter.mp h).2))
  exact fun x h e=>(B x h e).mpr (congrFun Z _)

end
end Torus.OrbitRay
