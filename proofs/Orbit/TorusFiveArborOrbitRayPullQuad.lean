import TorusFiveArborOrbitRayGraphCloud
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

theorem Viewpoint.pull_quad (P:Viewpoint S O W X₀)
    {a b c l r f:K} (V:∃x y:K,y≠0 ∧ quadraticForm a b c l r f x y≠0):
    ∃F:Pt→K,Shape 2 F ∧ F≠0 ∧ ∀u∈S.erase O,
      quadraticForm a b c l r f (coord W X₀ u).1 (coord W X₀ u).2=0→F u=0:=by
  let D (u:Pt):=a*X₀ u^2+b*X₀ u+c+l*(X₀ u*W u)+r*W u+f*W u^2
  have E (u:Pt) (U:W u≠0):D u=
      quadraticForm a b c l r f (coord W X₀ u).1 (coord W X₀ u).2*W u^2:=by
    unfold D coord quadraticForm
    dsimp;field_simp
  have A:=Shape.linear P.fx
  have B:=Shape.linear P.fw
  have J:Shape 2 D:=((((((Shape.power P.fx 2).scale a).add
    (A.raise.scale b)).add (Shape.low 2 c)).add ((A.mul B).scale l)).add
    (B.raise.scale r)).add ((Shape.power P.fw 2).scale f)
  refine ⟨D,J,?_,?_⟩
  · intro Y
    obtain ⟨x,y,Z,G⟩:=V
    obtain ⟨u,Q,R⟩:=P.surj (x,y) Z
    have H:=congrFun Y u
    rw [E u Q,R,Pi.zero_apply] at H
    exact mul_ne_zero G (pow_ne_zero 2 Q) H
  intro u U H
  rw [E u (P.hz u U),H,zero_mul]

theorem linear_many (H:Arc S) (N:S.card+d=p+2) (D:0<d) (R:129*d+128≤p):
    ∃J:Finset (XY p),J⊆S ∧ S.card≤J.card+4*d+1 ∧ Curved J 2:=by
  obtain ⟨O,Y⟩:=card_pos.mp (show 0<S.card by omega)
  obtain ⟨W,X₁,P⟩:=viewpoint H Y N D
  let V:=S.erase O
  let U:↥V→Pt:=Subtype.val
  have I:Function.Injective U:=Subtype.val_injective
  have J:=P.graph_cloud (U:=U) H (fun x=>x.property) I
  have L:Fintype.card ↥V+d=p+1:=by rw [Fintype.card_coe,card_erase_of_mem Y];omega
  have B:(2:K)≠0:=by
    have h:¬p∣2:=fun e=>Nat.not_le_of_lt (by omega:2<p) (Nat.le_of_dvd (by decide) e)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp h
  have T:(3:K)≠0:=by
    have h:¬p∣3:=fun e=>Nat.not_le_of_lt (by omega:3<p) (Nat.le_of_dvd (by decide) e)
    simpa using mt (ZMod.natCast_eq_zero_iff 3 p).mp h
  obtain ⟨a,b,c,l,r,f,Z,A,M,Q⟩:=J.most ZMod.pow_card (ZMod.card p) R L B T
  obtain ⟨F₁,C₁,G₁,E⟩:=P.pull_quad Z
  refine ⟨A.image U,?_,?_,F₁,C₁,G₁,?_⟩
  · intro x h
    obtain ⟨i,_,rfl⟩:=mem_image.mp h
    exact (mem_erase.mp i.property).2
  · rw [card_image_of_injective _ I]
    omega
  intro x h
  obtain ⟨i,u,rfl⟩:=mem_image.mp h
  exact E _ i.property (Q i u)

end
end Torus.OrbitRay
