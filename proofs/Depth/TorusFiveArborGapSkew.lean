import TorusFiveArborGapDual
namespace Torus.ArcGap
open Finset
variable {K I:Type} [Field K] {X Y:I→K}
noncomputable section

variable {A B C D E:I→K} {L R:(I→K)→ₗ[K]K} {s t:K}

def mix (X Y A B C D E:I→K) (i j:I):K:=
   A i+B i*X j+C i*X j^2+D i*Y j+E i*(X j*Y j)

def Skew (X Y A B C D E:I→K):Prop:=∀i j,mix X Y A B C D E i j+mix X Y A B C D E j i=0

theorem Skew.project (H:Skew X Y A B C D E) (Q:Pick X Y L s t):
    s • D + t • E + L A • (1:I→K) + L B • X + L C • X^2 + L D • Y + L E • (X*Y) = 0:=by
  ext i
  have W:A i • (1:I→K) + B i • X + C i • X^2 + D i • Y + E i • (X*Y)+
      (A+X i • B+X i^2 • C+Y i • D+(X i*Y i) • E)=0:=by
    ext j
    simp only [Pi.add_apply,Pi.one_apply,Pi.smul_apply,Pi.pow_apply,Pi.mul_apply,smul_eq_mul,Pi.zero_apply]
    have G:=H i j
    unfold mix at G
    linear_combination G
  have U:=congrArg L W
  simp only [map_add,map_smul,map_zero,Q.1,Q.2.1,Q.2.2.1,Q.2.2.2.1,Q.2.2.2.2,smul_eq_mul] at U
  simp only [Pi.add_apply,Pi.one_apply,Pi.smul_apply,Pi.pow_apply,Pi.mul_apply,smul_eq_mul,Pi.zero_apply]
  linear_combination U

theorem Skew.swapCoeff (H:Skew X Y A B C D E) (two:(2:K)≠0)
    (Q:Pick X Y L 1 0) (V:Pick X Y R 0 1):
    L D=0 ∧ R E=0 ∧ L E + R D=0:=by
  have J:=congrArg L (H.project Q)
  have U:=congrArg R (H.project V)
  have W:=congrArg R (H.project Q)
  simp only [map_add,map_smul,map_zero,Q.1,Q.2.1,Q.2.2.1,Q.2.2.2.1,Q.2.2.2.2,
    V.1,V.2.1,V.2.2.1,V.2.2.2.1,V.2.2.2.2,smul_eq_mul] at J U W
  refine ⟨?_,?_,?_⟩
  · apply mul_left_cancel₀ two
    linear_combination J
  · apply mul_left_cancel₀ two
    linear_combination U
  linear_combination W

def Cubic (X Y:I→K):Prop:=
  ∃a b c d:K,∀i,X i*Y i=a*X i^3+b*X i^2+c*X i+d

theorem Skew.cubic (H:Skew X Y A B C D E) (two:(2:K)≠0) (N:¬Relation X Y)
    (van:∀i,D i + X i*E i= -2*(X i*Y i)):Cubic X Y:=by
  obtain ⟨L,R,Q,V⟩:=dualPair N
  obtain ⟨J,U,W⟩:=H.swapCoeff two Q V
  refine ⟨R C / 2,(L C+R B)/2,(L B+R A)/2,L A/2,?_⟩
  intro i
  have T:=congrFun (H.project Q) i
  have S:=congrFun (H.project V) i
  simp only [Pi.add_apply,Pi.one_apply,Pi.smul_apply,Pi.pow_apply,Pi.mul_apply,smul_eq_mul,
    Pi.zero_apply,J,U] at T S
  field_simp
  linear_combination van i - T - X i * S + (X i*Y i) * W

end
end Torus.ArcGap
