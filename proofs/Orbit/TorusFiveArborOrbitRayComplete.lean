import TorusFiveArborOrbitRayReduce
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

theorem Shape.affine (H:Shape 1 F):Form F:=by
  obtain ⟨g,D,_,E⟩:=H.view
  refine ⟨(g 0).coeff 1,(g 1).coeff 0,(g 0).coeff 0,fun x=>?_⟩
  rw [E x,charts,sum_range_succ,sum_range_succ,sum_range_zero,
    eval_eq_sum_range' (show (g 0).natDegree<1+1 by have:=D 0;omega),
    eval_eq_sum_range' (show (g 1).natDegree<0+1 by have:=D 1;omega)]
  simp only [sum_range_succ,sum_range_zero]
  ring

theorem at_most_two (H:Arc S) (B:Shape 1 F) (Z:F≠0):
    (S.filter fun i=>F i=0).card≤2:=by
  by_contra! L
  obtain ⟨x,I,y,J,z,Q,xy,xz,yz⟩:=two_lt_card.mp L
  obtain ⟨X₁,X₂⟩:=mem_filter.mp I
  obtain ⟨Y₁,Y₂⟩:=mem_filter.mp J
  obtain ⟨Z₁,Z₂⟩:=mem_filter.mp Q
  have E:=H x X₁ y Y₁ z Z₁ xy xz yz
  obtain ⟨a,b,c,V⟩:=B.affine
  rw [V x] at X₂
  rw [V y] at Y₂
  rw [V z] at Z₂
  have A:a*det x y z=0:=by
    unfold det
    linear_combination (z.2-x.2)*(Y₂-X₂)-(y.2-x.2)*(Z₂-X₂)
  have D:b*det x y z=0:=by
    unfold det
    linear_combination (y.1-x.1)*(Z₂-X₂)-(z.1-x.1)*(Y₂-X₂)
  have R:=(mul_eq_zero.mp A).resolve_right E
  have T:=(mul_eq_zero.mp D).resolve_right E
  apply Z
  funext u
  simpa only [V u,Pi.zero_apply,R,T,zero_mul,zero_add] using X₂

theorem complete (H:Arc S) (T:Tangents S d) (N:S.card+d=p+2) (D:0<d) (M:2*d+1<p)
    (Q:Shape n F) (U:n≤2*d) (R:budget d+2 < (S.filter fun i=>F i=0).card):
    ∀u∈S,F u=0:=by
  intro O O₁
  by_contra Y
  have Z:F≠0:=by intro L;apply Y;rw [L];rfl
  have C:1<n:=lt_of_not_ge fun E=>by have:=at_most_two H (Q.mono E) Z;omega
  obtain ⟨W,X₁,P⟩:=viewpoint H O₁ N D
  let V:=S.filter fun i=>F i=0
  have E:V⊆S.erase O:=by
    intro x X₂
    exact mem_erase.mpr ⟨fun I=>Y (I ▸ (mem_filter.mp X₂).2),(mem_filter.mp X₂).1⟩
  obtain ⟨u,M₁⟩:=card_pos.mp (show 0<V.card from lt_trans (by omega) R)
  obtain ⟨s,g,G⟩:=P.slice Q Z (by omega) (P.hz u (E M₁))
  have L:=G.top P Y
  subst s
  obtain ⟨F₁,J,J₁,J₂⟩:=reduce P G H T U (by omega) D (by omega) E
    (fun _ B=>(mem_filter.mp B).2) R
  rw [Nat.sub_self] at J
  exact J₂.not_ge (at_most_two H J J₁)

end
end Torus.OrbitRay
