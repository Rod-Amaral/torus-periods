import TorusFiveChordAux
namespace Torus.Chord
open Polynomial Finset
open scoped Classical
variable {p a b k t n m : ℕ} [Fact p.Prime]
noncomputable section
local notation "F" => ZMod p
local notation "P" => Polynomial (ZMod p)

variable {D:Polynomial (ZMod p)} {A B:Fin b → Polynomial (ZMod p)}

def push (D:P) (m:ℕ) (A:Fin b → P) : Fin b→P :=
  fun i=> D * derivative (A i) + C (m:F) * derivative D * A i

theorem Small.push_bound (ha:Small A a) (hd:D.natDegree≤4) (m:ℕ) :
    Small (push D m A) (a+4) := by
  intro i
  apply natDegree_add_le_of_degree_le
  · apply natDegree_mul_le.trans
    have := natDegree_derivative_le (A i)
    have := ha i
    omega
  apply natDegree_mul_le.trans
  have:=natDegree_C_mul_le (m:F) (derivative D)
  have := natDegree_derivative_le D
  have := ha i
  omega

theorem diff_sum (A:Fin b→P) :
    derivative (foldAt A (X^p))=∑i:Fin b,derivative (A i)*(X^p)^i.val := by
  unfold foldAt
  have z : derivative ((X:P)^p)=0 := by simp [derivative_X_pow]
  rw [derivative_sum]
  apply sum_congr rfl
  intro i _
  rw [derivative_mul,derivative_pow,z,mul_zero,mul_zero,add_zero]

theorem push_sum (D:P) (A:Fin b→P) (m:ℕ) :
    foldAt (push D m A) (X^p)=
      D*derivative (foldAt A (X^p))+C (m:F)*derivative D*foldAt A (X^p) := by
  rw [diff_sum,foldAt,foldAt,mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [push];ring

theorem power_gradient (D:P) (m:ℕ) :
    D*derivative (D^m)=C (m:F)*derivative D*D^m := by
  cases m with
  | zero=>simp
  | succ k=>
    rw [derivative_pow,Nat.add_sub_cancel,pow_succ D]
    ring

theorem push_rule (D:P) (A B:Fin b→P) (m:ℕ) :
    aux D m (push D 0 A) (push D m B) = D*derivative (aux D m A B) := by
  rw [aux,push_sum,push_sum,aux,derivative_add,derivative_mul]
  simp only [Nat.cast_zero,map_zero,zero_mul,add_zero]
  linear_combination -(foldAt B (X^p)) * (power_gradient D m)

def traceAt (D:P) (m:ℕ) (A:Fin b→P) : ℕ→Fin b→P
  | 0 => A
  | n+1 => push D m (traceAt D m A n)

theorem trace_bound (ha:Small A a) (hd:D.natDegree≤4) (m k:ℕ) :
    Small (traceAt D m A k) (a+k*4) := by
  induction k with
  | zero=>simpa [traceAt]
  | succ n ih=>
    rw [traceAt,Nat.succ_mul,←add_assoc]
    exact ih.push_bound hd _

#print axioms push_rule
end
end Torus.Chord
