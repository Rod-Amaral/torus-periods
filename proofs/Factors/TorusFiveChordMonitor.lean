import TorusFiveChordRoots
namespace Torus.Chord
open Polynomial Finset
open scoped Classical
variable {p a b k t n m : ℕ} [Fact p.Prime]
noncomputable section
local notation "F" => ZMod p
local notation "P" => Polynomial (ZMod p)

variable {D:Polynomial (ZMod p)} {A B U V:Fin b → Polynomial (ZMod p)}

def monitor (D:P) (m:ℕ) (A B:Fin b→P) (i:ℕ) :=
  foldAt (traceAt D 0 A i) X+foldAt (traceAt D m B i) X

def run (D:P) (m:ℕ) (A B:Fin b→P) (i:ℕ) :=
  aux D m (traceAt D 0 A i) (traceAt D m B i)

theorem monitor_deg (ha:Small A a) (hb:Small B a) (hd:D.natDegree≤4)
    (m:ℕ) (i:Fin k) :
    (monitor D m A B i.val).natDegree < a+4*k+b+1 := by
  apply Nat.lt_succ_of_le
  apply natDegree_add_le_of_degree_le
  · apply ((trace_bound ha hd 0 i.val).bound X).trans
    rw [natDegree_X];omega
  · apply ((trace_bound hb hd m i.val).bound X).trans
    rw [natDegree_X];omega

theorem eval_fold (x:F) (A:Fin b→P) :
    eval x (foldAt A (X^p))=eval x (foldAt A X) := by
  simp only [foldAt,eval_finsetSum,eval_mul,eval_pow,eval_X,ZMod.pow_card]

theorem eval_run (x:F) (g:(eval x D)^m=1) (A B:Fin b→P) (i:ℕ) :
    eval x (run D m A B i)=eval x (monitor D m A B i) := by
  rw [run,aux,monitor,eval_add,eval_add,eval_mul,eval_pow,g,one_mul,eval_fold,eval_fold]

theorem matched (lt:k<p) (eq:∀ i:Fin k, monitor D m A B i.val=monitor D m U V i.val)
    (pm:0<m) (x:F) (g:(eval x D)^m=1) :
    (X-C x)^k ∣ aux D m A B-aux D m U V := by
  let G (i:ℕ) := run D m A B i - run D m U V i
  have step (i:ℕ) : G (i+1)=D*derivative (G i) := by
    simp only [G,run,traceAt,push_rule,map_sub,mul_sub]
  have nz:eval x D≠0:=by
    intro e
    rw [e,zero_pow pm.ne'] at g;exact zero_ne_one g
  have z (i:ℕ) (h:i<k) : eval x (G i)=0 := by
    unfold G
    rw [eval_sub,eval_run _ g,eval_run _ g,eq ⟨i,h⟩,sub_self]
  exact chain_root G step nz lt z

#print axioms matched
end
end Torus.Chord
