import TorusFiveArborOrbitRayFinite
namespace Torus.OrbitRay
open Finset Polynomial
open scoped Classical
noncomputable section
variable {R : Type} [CommRing R] {w v c : ℕ→R} {d s p a b n j r : ℕ}

variable {K:Type} [Field K] {A B D M:K[X]} {f g:ℕ→K[X]}
variable {I:Type} [Fintype I] {t z u V:I→K} {H:I→I→K}

def core (t:I→K):K[X]:=∏i,(X-C (t i))
def arm (t:I→K) (i:I):K[X]:=∏j∈univ.erase i,(X-C (t j))
def bar (t u:I→K):K[X]:=∑i,arm t i*C (u i)

def Kill (t u:I→K) (n:ℕ):Prop:=∀a<n,∑i,u i*t i^a=0

theorem arm_shift (t:I→K) (i:I):arm t i*(X-C (t i))=core t:=
  prod_erase_mul _ (fun j=>X-C (t j)) (mem_univ i)

theorem bar_at (u:I→K) (i:I):
    (bar t u).eval (t i)=(arm t i).eval (t i)*u i:=by
  rw [bar,eval_finsetSum,sum_eq_single_of_mem i (mem_univ _),eval_mul,eval_C]
  intro j _ N
  rw [eval_mul,arm,eval_prod,prod_eq_zero (mem_erase.mpr ⟨N.symm,mem_univ i⟩),zero_mul]
  simp

theorem arm_nonzero (J:Function.Injective t) (i:I):
    (arm t i).eval (t i)≠0:=by
  rw [arm,eval_prod]
  apply prod_ne_zero_iff.mpr
  intro j H
  rw [eval_sub,eval_X,eval_C]
  exact sub_ne_zero.mpr (J.ne (mem_erase.mp H).1.symm)

theorem bar_const (t u:I→K) (k:K):bar t (fun i=>k*u i)=C k*bar t u:=by
  simp only [bar,Finset.mul_sum,map_mul]
  apply sum_congr rfl
  intro i _
  ring

theorem bar_shift (P:∑i,u i=0) (t:I→K):bar t (fun i=>u i*t i)=X*bar t u:=by
  have E:∑i,core t*C (u i)=0:=by rw [←Finset.mul_sum,←map_sum,P,map_zero,mul_zero]
  rw [eq_comm,←sub_eq_zero,←E,bar,bar,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [←arm_shift t i,map_mul]
  ring

theorem Kill.shift (P:Kill t u n) (Q:j≤n):
    bar t (fun i=>u i*t i^j)=X^j*bar t u:=by
  induction j with
  | zero=>simp
  | succ j ih=>
    simp_rw [pow_succ (t _),←mul_assoc]
    rw [bar_shift (P _ Q),ih (by omega),pow_succ',mul_assoc]

end
end Torus.OrbitRay
