import TorusFiveArborOrbitRayCurved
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

theorem full_chart (Q:Quadratic S O) (A:O∈S):
    ∃D:Finset (XY p),S⊆D ∧ Curved D 2 ∧ ∃C:Chart D,C.O=O:=by
  let D:=univ.filter Q.on
  have E:S⊆D:=fun x h=>mem_filter.mpr ⟨mem_univ _,Q.eq _ h⟩
  have M (x) (h:x∈D):Q.on x:=(mem_filter.mp h).2
  have H:=Q.arc M
  have N (x) (h:x∈D.erase O):Q.W x≠0:=Q.unit (M _ (mem_erase.mp h).2) (mem_erase.mp h).1
  refine ⟨D,E,?_,?_⟩
  · let G (x:Pt):=Q.W x-(Q.a*Q.X x^2+Q.b*(Q.X x*Q.W x)+Q.c*Q.W x^2)
    have L:Shape 2 G:=(Shape.linear Q.wform).raise.sub
      ((((Shape.power Q.xform 2).scale Q.a).add
      (((Shape.linear Q.xform).mul (Shape.linear Q.wform)).scale Q.b)).add
        ((Shape.power Q.wform 2).scale Q.c))
    refine ⟨G,L,?_,?_⟩
    · let f (x:Pt):Pt:=(Q.W x,Q.X x)
      have I:Function.Injective f:=by
        intro x y g
        by_contra v
        exact (Q.distinct v).elim (fun j=>j (congrArg Prod.fst g.symm))
          (fun j=>j (congrArg Prod.snd g.symm))
      obtain ⟨x,g⟩:=Finite.surjective_of_injective I (0,1)
      have X₁:Q.W x=0:=congrArg Prod.fst g
      have X₂:Q.X x=1:=congrArg Prod.snd g
      intro U₁
      have V:=congrFun U₁ x
      simp [G,X₁,X₂,Q.nonzero] at V
    intro x h
    apply sub_eq_zero.mpr
    rw [←mul_assoc Q.b]
    exact M x h
  let Y:=fun z=>(1-Q.b*Q.X z-Q.c*Q.W z)/Q.a
  have ha:=Q.nonzero
  have bridge (z):Q.X z^2=Q.W z*Y z ↔ Q.on z:=by
    unfold Y Quadratic.on Surface
    constructor
    · intro E
      field_simp at E
      linear_combination -E
    intro E
    field_simp
    linear_combination -E
  have span (f:XY p→K) (h:Form f):∃a b c:K,∀z,f z=a*Q.W z+b*Q.X z+c*Y z:=by
    obtain ⟨a,b,G⟩:=Q.frame.expand _ h
    refine ⟨a+f O*Q.c,b+f O*Q.b,f O*Q.a,fun z=>?_⟩
    rw [G z]
    unfold Y
    field_simp
    ring
  refine ⟨⟨O,E A,Q.W,Q.X,Y,fun z=>Q.X z/Q.W z,fun z h w=>N z (mem_erase.mpr ⟨w,h⟩),?_,?_,
    fun i hi e j hj l V=>Q.frame.inject H (E A) N (mem_erase.mpr ⟨e,hi⟩) (mem_erase.mpr ⟨l,hj⟩) V,
    span,?_⟩,rfl⟩
  · intro z h w
    exact (mul_div_cancel₀ _ (N z (mem_erase.mpr ⟨w,h⟩))).symm
  · intro z h w
    have N:=N z (mem_erase.mpr ⟨w,h⟩)
    have E:=(bridge z).mpr (M z h)
    field_simp
    linear_combination -E
  intro z h v
  exact h (mem_filter.mpr ⟨mem_univ _,(bridge z).mp (sub_eq_zero.mp v)⟩)

end
end Torus.OrbitRay
