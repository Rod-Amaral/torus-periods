import TorusFiveArborGapGraph
namespace Torus.ArcGap
open Finset
variable {K I:Type} [Field K] {X Y:I→K}
noncomputable section

variable [Fintype K]

theorem Graph.product (G:Graph X Y) (size:7≤Fintype.card K)
    (z:K) (nz:z≠0):∃i j k, X i≠X j ∧ X i≠X k ∧ X j≠X k ∧ X i*X j*X k=z:=by
  have E:∃t:K,t≠0 ∧ t≠1 ∧ t≠z ∧ t^2≠z:=by
    by_cases H:∃v:K,v^2=z
    · obtain ⟨v,rfl⟩:=H
      obtain ⟨t,A,B,C,D,F⟩:=spare size 0 1 (v^2) v (-v)
      exact ⟨t,A,B,C,fun W=>(sq_eq_sq_iff_eq_or_eq_neg.mp W).elim D F⟩
    obtain ⟨t,A,B,C,_⟩:=spare size 0 1 z z z
    exact ⟨t,A,B,C,fun e=>H ⟨_,e⟩⟩
  obtain ⟨t,A,B,C,D⟩:=E
  obtain ⟨i,U⟩:=G.sur 1 one_ne_zero
  obtain ⟨j,V⟩:=G.sur t A
  obtain ⟨k,W⟩:=G.sur (z/t) (div_ne_zero nz A)
  refine ⟨i,j,k,?_⟩
  rw [U,V,W,one_mul,mul_div_cancel₀ _ A]
  refine ⟨B.symm,fun H=>C ?_,fun H=>D ?_,rfl⟩
  · simpa using (eq_div_iff A).mp H
  rw [sq];exact (eq_div_iff A).mp H

def Shape (X Y:I→K):Prop:=
  ∃a b c:K,a≠0 ∧ ∀i,Y i=a*X i^2+b*X i+c

theorem Graph.shape (G:Graph X Y) (size:7≤Fintype.card K) (H:Cubic X Y):
    Shape X Y ∨ Shape (fun i=>(X i)⁻¹) (fun i=>Y i/X i):=by
  obtain ⟨a,b,c,d,T⟩:=H
  by_cases A:a=0
  · subst a
    have D:d≠0:=by
      intro N
      subst d
      apply G.notLine size 1 b c 0 one_ne_zero
      intro i h
      apply mul_left_cancel₀ h
      linear_combination T i
    right
    refine ⟨d,c,b,D,fun i=>?_⟩
    have:=G.nz i
    field_simp
    linear_combination T i
  have D:d=0:=by
    by_contra Nd
    obtain ⟨i,j,k,I,J,W,L⟩:=G.product size (-d/a) (div_ne_zero (neg_ne_zero.mpr Nd) A)
    have R:=(eq_div_iff A).mp L
    apply G.arc i j k I J W
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (G.nz i) (G.nz j)) (G.nz k))
    linear_combination X i*X j*(X j-X i)*T k - X i*X k*(X k-X i)*T j +
      X j*X k*(X k-X j)*T i + (X j-X i)*(X k-X i)*(X k-X j)*R
  subst d
  left
  refine ⟨a,b,c,A,fun i=>?_⟩
  apply mul_left_cancel₀ (G.nz i)
  linear_combination T i

theorem Graph.conic (G:Graph X Y) (size:7≤Fintype.card K)
    (two:(2:K)≠0) {A B C D E:I→K} (H:Skew X Y A B C D E)
    (van:∀i,D i + X i*E i= -2*(X i*Y i)):
    Shape X Y ∨ Shape (fun i=>(X i)⁻¹) (fun i=>Y i/X i):=by
  apply G.shape size
  by_cases R:Relation X Y
  · exact G.relCubic size R
  exact H.cubic two R van

end
end Torus.ArcGap
