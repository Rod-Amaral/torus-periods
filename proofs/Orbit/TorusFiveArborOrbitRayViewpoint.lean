import TorusFiveArborOrbitRayTable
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

structure Viewpoint (S:Finset (XY p)) (O:XY p) (W X₀:Pt→K):Prop where
  mem:O∈S
  frame:Frame O W X₀
  hz:∀u∈S.erase O,W u≠0
  fw:Form W
  fx:Form X₀

theorem viewpoint (H:Arc S) (B:O∈S) (N:S.card+d=p+2) (D:0<d):
    ∃W X₀:Pt→K,Viewpoint S O W X₀:=by
  obtain ⟨m,M⟩:=card_pos.mp (show 0<(missing S O).card by rw [missing_card H B N];exact D)
  obtain ⟨n,Q⟩:=exists_ne m
  refine ⟨ev O m,ev O n,⟨B,frame_ev _ _ _ Q.symm,?_,ev_form _ _,ev_form _ _⟩⟩
  intro u U L
  have K₁:=pairNZ H B (mem_erase.mp U).2 (mem_erase.mp U).1.symm
  exact K₁ (by rw [pairForm,prod_eq_zero M L,mul_zero])

def coord (W X₀:Pt→K) (v:Pt):Pt:=(X₀ v/W v,(W v)⁻¹)

theorem Viewpoint.expand (P:Viewpoint S O W X₀) (L:Form F):
    ∃a b:K,∀v:Pt,W v≠0→F v/W v=a+b*(coord W X₀ v).1+F O*(coord W X₀ v).2:=by
  obtain ⟨a,b,G⟩:=P.frame.expand F L
  refine ⟨a,b,fun v V=>?_⟩
  rw [G v,coord]
  dsimp
  field_simp

theorem Viewpoint.restrict (P:Viewpoint S O W X₀) (L:Form F)
    (M:u∈S.erase O) (R:F u=0):
    ∃b:K,∀v∈S.erase O,F v/W v=
      tilted b (F O) (coord W X₀ u).1 (coord W X₀ u).2 (coord W X₀ v):=by
  obtain ⟨a,b,G⟩:=P.expand L
  have Q:=G u (P.hz u M)
  rw [R,zero_div] at Q
  refine ⟨b,fun v V=>?_⟩
  rw [G v (P.hz v V),tilted]
  linear_combination -Q

theorem Viewpoint.principal (P:Viewpoint S O W X₀) (T:Tangents S d):
    ∃Q:K[X],Q.natDegree≤d ∧ ∀v∈S.erase O,
      T.value v O/(W v)^d=Q.eval (coord W X₀ v).1:=by
  choose a b G using fun i=>P.expand (T.form O P.mem i)
  have V:=degProd (s:=univ) (fun i _=>(constDeg 1 (a i)).add (varDeg.scale (b i)))
  rw [card_univ,Fintype.card_fin,mul_one] at V
  obtain ⟨Q,D,E⟩:=V.scale ((-1:K)^(d+1)*T.scale O)
  refine ⟨Q,D,fun v M=>?_⟩
  rw [E,Tangents.value,T.sym _ (mem_erase.mp M).2 _ P.mem (mem_erase.mp M).1,←mul_assoc,
    mul_div_assoc]
  congr 1
  have B (i:Fin d) :T.lines O i v/W v=a i+b i*(coord W X₀ v).1:=by
    rw [G i v (P.hz v M),T.van O P.mem i,zero_mul,add_zero]
  simp_rw [←B,prod_div_distrib,prod_const,card_univ,Fintype.card_fin]

end
end Torus.OrbitRay
