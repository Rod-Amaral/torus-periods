import TorusFiveArborGapAxis
namespace Torus.ArcGap
open Finset
variable {K I:Type} [Field K] {X Y:I→K}
noncomputable section

def Lifted (X Y:I→K) (Z:I→I→K):Prop:=
  ∀i,∃r a b c d e f:K,r*c*f=X i ∧ a+b*X i+c*Y i=0 ∧ d+e*X i+f*Y i=0 ∧
  ∀j,Z i j=r*(a+b*X j+c*Y j)*(d+e*X j+f*Y j)

theorem Lifted.row {Z:I→I→K} (V:Lifted X Y Z) (i:I):
    ∃A B C D E:K,D+X i*E= -2*(X i*Y i) ∧
      ∀j,Z i j=A+B*X j+C*X j^2+D*Y j+E*(X j*Y j)+X i*Y j^2-X j*Y i^2:=by
  obtain ⟨r,a,b,c,d,e,f,L,M,N,W⟩:=V i
  refine ⟨r*a*d,r*(a*e+b*d)+Y i^2,r*b*e,r*(a*f+d*c),r*(b*f+e*c),?_,?_⟩
  · linear_combination r*f*M+r*c*N-2*Y i*L
  intro j
  rw [W]
  linear_combination Y j^2*L

theorem Lifted.finish [Fintype K] {Z:I→I→K} (V:Lifted X Y Z)
    (G:Graph X Y) (size:7≤Fintype.card K) (two:(2:K)≠0)
    (S:∀i j,Z i j+Z j i=0):
    Shape X Y ∨ Shape (fun i=>(X i)⁻¹) (fun i=>Y i/X i):=by
  choose A B C D E P Q using V.row
  have H:Skew X Y A B C D E:=by
    intro i j
    have R:=S i j
    rw [Q i j,Q j i] at R
    unfold mix
    linear_combination R
  exact G.conic size two H P

end
end Torus.ArcGap
