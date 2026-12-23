import TorusFiveTwinGraphs
namespace Torus.Strips
open Finset
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
open Polynomial
noncomputable section

def probe (S : Finset (XY q)) (b v : XY q) : Q :=
  ∏ w∈S, (if b.1=w.1 then v.2-w.2 else v.1-w.1)

theorem probe_ne {S : Finset (XY q)} {b : XY q} (no : b∉S) : probe S b b≠0 := by
  apply prod_ne_zero_iff.mpr
  intro w hw
  split
  next h => exact sub_ne_zero.mpr (fun e => no ((Prod.ext h e : b=w).symm ▸ hw))
  next h => exact sub_ne_zero.mpr h

theorem probe_zero {S : Finset (XY q)} (b : XY q) {v : XY q} (mem : v∈S) :
    probe S b v=0 := by
  unfold probe
  exact prod_eq_zero mem (by simp)

theorem probe_sum {S : Finset (XY q)} (b : XY q) (size : 2*S.card<q-1)
    (A B : Q[X]) (da : A.natDegree≤2) (db : B.natDegree≤2) :
    ∑ t:Q, probe S b (eval t A,eval t B)=0 := by
  let factor (w : XY q) := if b.1=w.1 then B-C w.2 else A-C w.1
  let F : Q[X] := ∏ w∈S, factor w
  have deg : F.natDegree<q-1 := by
    refine lt_of_le_of_lt (natDegree_prod_le S factor) ?_
    have le : ∑ w∈S,(factor w).natDegree ≤ ∑ _w∈S, 2 := by
      apply sum_le_sum
      intro i _
      unfold factor
      split <;> apply (natDegree_sub_le _ _).trans <;> simp [da,db]
    rw [sum_const,smul_eq_mul] at le
    omega
  have eq (x:Q) : probe S b (eval x A,eval x B)=eval x F := by
    rw [probe,show F=∏ w∈S, factor w from rfl,eval_prod]
    apply prod_congr rfl
    intro w _
    unfold factor
    split <;> simp
  simp_rw [eq,eval_eq_sum_range]
  rw [sum_comm]
  apply sum_eq_zero
  intro i hi
  rw [←mul_sum,FiniteField.sum_pow_lt_card_sub_one _ i
    (by rw [ZMod.card];have := mem_range.mp hi;omega),mul_zero]

theorem probe_all {S : Finset (XY q)} (b : XY q) (size : 2*S.card<q-1) :
    ∑ w:XY q, probe S b w=0 := by
  rw [Fintype.sum_prod_type]
  exact sum_eq_zero fun x _ => by
    simpa using probe_sum b size (C x) X (by simp) (by simp)

#print axioms probe_sum
end
end Torus.Strips
