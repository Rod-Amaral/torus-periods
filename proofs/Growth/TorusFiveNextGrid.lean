import TorusFiveCodeActive
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


def rwgt (a b x:T) := (if a=x then 2 else 0)+(if b=x then 1 else 0)

def sight (M R:T→T) (i x r:T) :=
  rwgt (M (i+1)) (R (i+1)) (x+r) + rwgt (M (i-1)) (R (i-1)) (x-r)

def strip (M R:T→T) (s:T) :=
  s≠0→ (∀i:T,sight M R i (M i) s≤2 ∧ sight M R i (R i) s≤2 ∧
    sight M R i (M i) (-s)≤3 ∧ sight M R i (R i) (-s)≤3 ∧
    (M i=R i → sight M R i (M i) s=0 ∧ sight M R i (M i) (-s)≤1)) →
    (∀i:T,M i=R i) ∨
    ((∀i:T,M i≠R i) ∧ (∃t:T,∀i:T,M i≠t ∧ R i≠t) ∧
      ∃i:T,0<sight M R i (M i) 1 ∧ 0<sight M R i (M i) 2 ∧
        sight M R i (M i) 1 + sight M R i (M i) 2≤3)

set_option synthInstance.maxSize 2048 in
instance check_strip (M R:T→T) (s:T) : Decidable (strip M R s) := by
  unfold strip
  infer_instance

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8192 in
theorem strip_test : ∀u v w a b c s:T, strip (triple u v w) (triple a b c) s := by decide

theorem strip_all (M R:T→T) (s:T) : strip M R s := by
  have g:=strip_test (M 0) (M 1) (M 2) (R 0) (R 1) (R 2) s
  rwa [recode,recode] at g

#print axioms strip_all

end Torus.Pencil.Trio
