import TorusFiveArborOrbitRayFence

namespace Torus.OrbitRay.Jet
open Finset Polynomial
open scoped Classical
noncomputable section

variable {K:Type} [Field K] {F G H:Plane K} {u v w:Power} {m n d e:ℕ}

variable {I:Type} {t z:I→K} {i j k:I} {p:ℕ}

def traceOn (t z:I→K) (i:I):Plane K→+* K[X]:=
  MvPolynomial.eval₂Hom C (fun b=>if b then C (z i)-C (t i)*X else X)

def linePt (t z:I→K) (i:I) (s:K) (b:Bool):K:=if b then z i-t i*s else s

def lit (P:K[X]):Plane K:=eval₂RingHom MvPolynomial.C (MvPolynomial.X false) P

@[simp] theorem traceOn_C (t z:I→K) (i:I) (c:K):
    traceOn t z i (MvPolynomial.C c)=C c:=MvPolynomial.eval₂Hom_C ..

@[simp] theorem traceOn_X (t z:I→K) (i:I) (b:Bool):
    traceOn t z i (MvPolynomial.X b)=if b then C (z i)-C (t i)*X else X:=by
  simp [traceOn,MvPolynomial.eval₂Hom]

theorem traceOn_eval (t z:I→K) (i:I) (s:K) (F:Plane K):
    (traceOn t z i F).eval s=MvPolynomial.eval (linePt t z i s) F:=by
  have E:(evalRingHom s).comp (traceOn t z i)=MvPolynomial.eval (linePt t z i s):=by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    intro b
    cases b<;>simp [linePt]
  exact DFunLike.congr_fun E _

@[simp] theorem traceOn_lit (t z:I→K) (i:I) (P:K[X]):traceOn t z i (lit P)=P:=by
  have E:(traceOn t z i).comp (eval₂RingHom MvPolynomial.C (MvPolynomial.X false))=
      RingHom.id K[X]:=by
    apply Polynomial.ringHom_ext
    · intro c; simp [eval₂RingHom]
    simp [eval₂RingHom]
  exact DFunLike.congr_fun E _

theorem lit_size (P:K[X]):(lit P).totalDegree≤P.natDegree:=by
  conv_lhs=>rw [lit,P.as_sum_range_C_mul_X_pow,map_sum]
  apply (MvPolynomial.totalDegree_finsetSum ..).trans
  apply Finset.sup_le
  intro i h
  simp only [map_mul,map_pow]
  apply (MvPolynomial.totalDegree_mul ..).trans
  simp [eval₂RingHom,MvPolynomial.totalDegree_X_pow]
  exact Nat.le_of_lt_succ (mem_range.mp h)

theorem traceOn_size (t z:I→K) (i:I) (F:Plane K):(traceOn t z i F).natDegree≤F.totalDegree:=by
  conv_lhs=>rw [F.as_sum,map_sum]
  apply natDegree_sum_le_of_forall_le
  intro u h
  rw [MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (by simp),Fintype.prod_bool]
  simp only [map_mul,map_pow,traceOn_C,traceOn_X,ite_true,Bool.false_eq_true,ite_false]
  apply natDegree_mul_le.trans
  rw [natDegree_C,zero_add]
  apply natDegree_mul_le.trans
  rw [natDegree_pow,natDegree_pow,natDegree_X,mul_one]
  have E:(C (z i)-C (t i)*X).natDegree≤1:=by
    apply (natDegree_sub_le ..).trans
    apply max_le (by simp)
    exact natDegree_mul_le.trans (by simp)
  have H:wt u≤F.totalDegree:=MvPolynomial.le_totalDegree h
  rw [wt_def] at H
  exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ E) _) (by rwa [mul_one])

end
end Torus.OrbitRay.Jet
