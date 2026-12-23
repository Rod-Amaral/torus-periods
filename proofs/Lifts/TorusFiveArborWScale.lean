import TorusFiveArborFillSharp
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.Taylor
namespace Torus.Projection.Energy.Wronski
open Finset Polynomial
open scoped Classical
noncomputable section
variable {p a b k l d n r m i j : ℕ} [Fact p.Prime] {ι κ:Type}
local notation "F" => ZMod p
local notation "Poly" => Polynomial (ZMod p)


theorem top_prod (s:Finset ι) (f:ι→Poly) (n:ι→ℕ)
    (H:∀i∈s,(f i).natDegree≤n i) :
    (∏i∈s,f i).coeff (∑i∈s,n i)=∏i∈s,(f i).coeff (n i):=by
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s I ih=>
    have B:∀j∈s,(f j).natDegree≤n j:=fun j J=>H j (mem_insert_of_mem J)
    have D:(∏j∈s,f j).natDegree≤∑j∈s,n j:=
      (natDegree_prod_le s f).trans (sum_le_sum B)
    rw [prod_insert I,prod_insert I,sum_insert I,
      coeff_mul_add_eq_of_natDegree_le (H i (mem_insert_self _ _)) D,ih B]

def scaled (f:Poly) (i:ℕ) := derivative^[i] f * X^i

theorem scaled_le (f:Poly) (i:ℕ) : (scaled f i).natDegree ≤ f.natDegree:=by
  unfold scaled
  by_cases D:f.natDegree< i
  · rw [iterate_derivative_eq_zero D,zero_mul,natDegree_zero]
    omega
  apply natDegree_mul_le.trans
  rw [natDegree_X_pow]
  have :=natDegree_iterate_derivative f i
  omega

theorem scaled_top (f:Poly) (i:ℕ) :
    (scaled f i).coeff f.natDegree=f.leadingCoeff * (f.natDegree.descFactorial i:F) :=by
  rw [scaled,coeff_mul_X_pow']
  split
  · rename_i L
    rw [coeff_iterate_derivative,Nat.sub_add_cancel L,coeff_natDegree,nsmul_eq_mul,mul_comm]
  rename_i L
  rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega),Nat.cast_zero,mul_zero]

end
end Torus.Projection.Energy.Wronski
