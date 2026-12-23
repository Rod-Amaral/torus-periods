import TorusFiveArborOrbitRayGraph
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

def link (x y:Pt) (t:K):Pt:=(x.1+t*(y.1-x.1),x.2+t*(y.2-x.2))

theorem start (x y:Pt):link x y 0=x:=by simp [link]
theorem finish (x y:Pt):link x y 1=y:=by simp [link]

theorem affine (L:Form F) (x y:Pt) (t:K):
    F (link x y t)=F x+t*(F y-F x):=by
  obtain ⟨a,b,c,W⟩:=L
  rw [W,W,W,link]
  dsimp;ring

theorem Shape.along (H:Shape n F) (x y:Pt):Deg n (fun t=>F (link x y t)):=by
  induction H with
  | low n a=>exact constDeg _ _
  | add _ _ J L=>exact J.add L
  | @step n F G _ T J=>
    have H₁:Deg 1 (fun t=>G (link x y t)):=by
      simp_rw [affine T,mul_comm _ (G y-G x)]
      exact (constDeg 1 _).add (varDeg.scale _)
    exact J.mul H₁

theorem Shape.across (H:Shape n F) (D:n+1<p) (V:Form W)
    (Q:W u≠0) (R:∀v,W v≠0→F v=0):F=0:=by
  funext v
  by_cases L:W v=0
  case neg=>exact R v L
  have E:=(H.along v u).ext (constDeg n 0) (t:=id)
    (s:=(univ:Finset (ZMod p)).erase 0) (fun _ _ _ _ g=>g) (by
      rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card];omega) (by
        intro a A
        apply R
        rw [affine V,L,sub_zero,zero_add]
        exact mul_ne_zero (mem_erase.mp A).1 Q)
  simpa only [start,Pi.zero_apply] using congrFun E 0

theorem Viewpoint.transform (P:Viewpoint S O W X₀) (H:Shape n F):
    ∃G:Pt→K,Shape n G ∧ ∀v:Pt,W v≠0→G (coord W X₀ v)=F v/(W v)^n:=by
  induction H with
  | low n a=>
    have H:=Shape.power (p:=p) (F:=Prod.snd) ⟨0,1,0,by simp⟩ n
    exact ⟨_,H.scale a,fun v _=>by simp [coord,div_eq_mul_inv]⟩
  | add _ _ J L=>
    obtain ⟨f,B,D⟩:=J
    obtain ⟨g,R,E⟩:=L
    exact ⟨_,B.add R,fun v U=>by dsimp only;rw [D v U,E v U,add_div]⟩
  | @step n F G _ T J=>
    obtain ⟨f,B,D⟩:=J
    obtain ⟨a,b,E⟩:=P.expand T
    have V:Form (fun v:Pt=>a+b*v.1+G O*v.2):=⟨b,G O,a,fun v=>by ring⟩
    refine ⟨_,B.step V,fun v U=>?_⟩
    dsimp only
    rw [D v U,←E v U,pow_succ,div_mul_div_comm]

theorem Viewpoint.surj (P:Viewpoint S O W X₀) (v:Pt) (Z:v.2≠0):
    ∃x,W x≠0 ∧ coord W X₀ x=v:=by
  let f (x:Pt):Pt:=(W x,X₀ x)
  have J:Function.Injective f:=by
    intro x y A
    have H (g:Pt→K) (V:Form g):g x=g y:=by
      obtain ⟨a,b,E⟩:=P.frame.expand g V
      exact (E x).trans <| by rw [show W x=W y from congrArg Prod.fst A,
        show X₀ x=X₀ y from congrArg Prod.snd A,E y]
    exact Prod.ext (H Prod.fst ⟨1,0,0,by simp⟩) (H Prod.snd ⟨0,1,0,by simp⟩)
  obtain ⟨x,R⟩:=Finite.surjective_of_injective J (v.2⁻¹,v.1*v.2⁻¹)
  have A:W x=v.2⁻¹:=congrArg Prod.fst R
  have B:X₀ x=v.1*v.2⁻¹:=congrArg Prod.snd R
  refine ⟨x,by rw [A];exact inv_ne_zero Z,?_⟩
  rw [coord,A,B,mul_div_cancel_right₀ _ (inv_ne_zero Z),inv_inv]

end
end Torus.OrbitRay
