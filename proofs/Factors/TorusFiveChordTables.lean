import TorusFiveStackUnified
namespace Torus.Chord
open Polynomial Finset
open scoped Classical
variable {p a b k t n m : ℕ} [Fact p.Prime]
noncomputable section
local notation "F" => ZMod p
local notation "P" => Polynomial (ZMod p)

def row (v : Fin a → F) : P := ∑ i:Fin a,C (v i)*X^i.val

theorem row_degree (v:Fin a → F) : (row v).natDegree ≤ a := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow];exact i.isLt.le)

theorem row_coeff (v:Fin a → F) (i:Fin a) : (row v).coeff i.val=v i := by
  unfold row
  rw [finsetSum_coeff]
  simp [Fin.ext_iff.symm]

def foldAt (A:Fin b → P) (Y:P) : P := ∑j:Fin b,A j*Y^j.val

def Small (A:Fin b → P) (a:ℕ) := ∀ j,(A j).natDegree≤a

theorem foldAt_sub (A B:Fin b → P) (Y:P) : foldAt (A-B) Y=foldAt A Y-foldAt B Y := by
  simp only [foldAt,Pi.sub_apply,sub_mul,sum_sub_distrib]

theorem Small.bound {A:Fin b → P} (ha:Small A a) (Y:P) :
    (foldAt A Y).natDegree≤a+b*Y.natDegree := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact natDegree_mul_le.trans (Nat.add_le_add (ha i) (by
    rw [natDegree_pow];exact Nat.mul_le_mul_right _ i.isLt.le))

theorem Small.diff {A B:Fin b → P} (ha:Small A a) (hb:Small B a) : Small (A-B) a :=
  fun i=>(natDegree_sub_le_of_le (ha i) (hb i)).trans (max_le le_rfl le_rfl)

theorem flat_zero (A:Fin b → P) (hb:b<p) (h:∀x:F, foldAt A (C x)=0) : A=0 := by
  funext i
  ext j
  let v : Fin b→F:=fun u=>(A u).coeff j
  have vanish (x:F) : eval x (row v)=0 := by
    have e:=congrArg (fun Q:P=>Q.coeff j) (h x)
    simp only [foldAt,finsetSum_coeff,←map_pow,coeff_mul_C,coeff_zero] at e
    simpa only [row,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X] using e
  have zero:row v=0:=eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (f:=id) Function.injective_id vanish (by rw [ZMod.card];exact (row_degree v).trans_lt hb)
  have := row_coeff v i
  rw [zero,coeff_zero] at this
  exact this.symm.trans (coeff_zero j).symm

#print axioms flat_zero
end
end Torus.Chord
