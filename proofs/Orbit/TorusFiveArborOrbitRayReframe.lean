import TorusFiveArborOrbitRayConic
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

theorem frame_nonzero (P:Frame O W X₀):W≠0:=by
  intro E
  obtain ⟨c,R⟩:=P.factor
  have H:=R (0,0) (1,0) (0,1)
  simp [E,det] at H

theorem frame_origin (P:Frame O W X₀) (L:W u=0) (M:X₀ u=0):u=O:=by
  have E (f:Pt→K) (h:Form f):f u=f O:=by
    obtain ⟨a,b,G⟩:=P.expand _ h
    rw [G u,L,M,mul_zero,mul_zero,zero_add,zero_add]
  exact Prod.ext (E _ ⟨1,0,0,fun _=>by simp⟩) (E _ ⟨0,1,0,fun _=>by simp⟩)

theorem reframe (H:Arc S) (L:4<S.card) (P:Frame O W X₀) (D:Form W) (M:Form X₀)
    (a b c:K) (Z:∀u∈S,W u=a*X₀ u^2+b*X₀ u*W u+c*W u^2):
    Nonempty (Quadratic S O):=by
  have A:a≠0:=by
    intro E
    subst a
    let V (u:Pt):=1-b*X₀ u-c*W u
    have B:Shape 1 V:=((Shape.low 1 1).sub ((Shape.linear M).scale b)).sub
      ((Shape.linear D).scale c)
    have R:V≠0:=by
      intro G
      have T:=congrFun G O
      simp [V,P.vanish] at T
    let U:=S.filter fun i=>W i=0
    let Y:=S.filter fun i=>V i=0
    have C:S⊆U∪Y:=by
      intro u Q
      have J:W u*V u=0:=by
        unfold V
        linear_combination Z u Q
      exact mem_union.mpr ((mul_eq_zero.mp J).imp (fun j=>mem_filter.mpr ⟨Q,j⟩)
        (fun j=>mem_filter.mpr ⟨Q,j⟩))
    have R₁:=card_le_card C
    have R₂:=(card_union_le U Y).trans
      (Nat.add_le_add (at_most_two H (Shape.linear D) (frame_nonzero P)) (at_most_two H B R))
    omega
  refine ⟨⟨W,X₀,P,D,M,?_,a,b,c,A,Z⟩⟩
  intro u U E
  obtain ⟨V,Y⟩:=mem_erase.mp U
  have B:=Z u Y
  rw [E,mul_zero,zero_pow (by decide:2≠0),mul_zero,add_zero,add_zero] at B
  exact V (frame_origin P E (sq_eq_zero_iff.mp ((mul_eq_zero.mp B.symm).resolve_left A)))

end
end Torus.OrbitRay
