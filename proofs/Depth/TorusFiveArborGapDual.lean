import TorusOverlap
import Mathlib.LinearAlgebra.Basis.VectorSpace
namespace Torus.ArcGap
open Finset
variable {K I:Type} [Field K] {X Y:I→K}
noncomputable section

def Relation (X Y:I→K):Prop:=
  ∃a b c d e:K,(a≠0 ∨ b≠0 ∨ c≠0 ∨ d≠0 ∨ e≠0) ∧
    ∀i,a+b*X i+c*(X i)^2+d*Y i+e*(X i*Y i)=0

def evalFive (X Y:I→K):(K×K×K×K×K)→ₗ[K](I→K) where
  toFun v i:=v.1+v.2.1*X i+v.2.2.1*(X i)^2+v.2.2.2.1*Y i+v.2.2.2.2*(X i*Y i)
  map_add' v w:=by ext i; simp; ring
  map_smul' c v:=by ext i; simp; ring

def Pick (X Y:I→K) (L:(I→K)→ₗ[K]K) (s t:K):Prop:=
  L 1=0 ∧ L X=0 ∧ L (X^2)=0 ∧ L Y=s ∧ L (X*Y)=t

theorem dualPair (H:¬Relation X Y):
    ∃L R:(I→K)→ₗ[K]K,Pick X Y L 1 0 ∧ Pick X Y R 0 1:=by
  have E:LinearMap.ker (evalFive X Y)=⊥:=by
    apply eq_bot_iff.mpr
    rintro ⟨a,b,c,d,e⟩ W
    have B:=LinearMap.mem_ker.mp W
    have V:¬(a≠0 ∨ b≠0 ∨ c≠0 ∨ d≠0 ∨ e≠0):=fun N=>
      H ⟨a,b,c,d,e,N,fun i=>congrFun B i⟩
    push Not at V
    simp [V.1,V.2.1,V.2.2.1,V.2.2.2.1,V.2.2.2.2]
  obtain ⟨G,A⟩:=(evalFive X Y).exists_leftInverse_of_injective E
  have W (a b c d e:K):G (fun i=>a+b*X i+c*(X i)^2+d*Y i+e*(X i*Y i))=(a,b,c,d,e):=
    DFunLike.congr_fun A (a,b,c,d,e)
  have f₀:G 1=(1,0,0,0,0):=by simpa [Pi.one_def] using W 1 0 0 0 0
  have f₁:G X=(0,1,0,0,0):=by simpa using W 0 1 0 0 0
  have f₂:G (X^2)=(0,0,1,0,0):=by simpa [Pi.pow_def] using W 0 0 1 0 0
  have f₃:G Y=(0,0,0,1,0):=by simpa using W 0 0 0 1 0
  have f₄:G (X*Y)=(0,0,0,0,1):=by simpa [Pi.mul_def] using W 0 0 0 0 1
  let L:(I→K)→ₗ[K]K:=⟨⟨fun f=>(G f).2.2.2.1,by intros;simp⟩,by intros;simp⟩
  let R:(I→K)→ₗ[K]K:=⟨⟨fun f=>(G f).2.2.2.2,by intros;simp⟩,by intros;simp⟩
  refine ⟨L,R,?_⟩
  simp [Pick,L,R,f₀,f₁,f₂,f₃,f₄]

end
end Torus.ArcGap
