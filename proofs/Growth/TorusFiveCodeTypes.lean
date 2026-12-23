import TorusFiveTrioWide
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


def quantity (M R:T→T) (c:T) : ℕ :=
  weight (M 0) (R 0) c + weight (M 1) (R 1) c + weight (M 2) (R 2) c

def forkRow (M R:T→T) (i:T) :=
  M i = R (i+1) ∧ M i = R (i-1) ∧ core M R i 1=2 ∧ core M R i 2=2

def reduced (M R:T→T) :=
  (∀c:T,quantity M R c=1 ∨ quantity M R c=4) ∧ ∃i:T,forkRow M R i

def sharp (M R:T→T) :=
  (∀i:T,M i≠R i) → (∀i:T,core M R i 1≤3 ∧ core M R i 2≤3 ∧ ray M R i (R i) 1≤3 ∧ ray M R i (R i) 2≤3) →
  (∃i:T,openRay M R i ∧ core M R i 1+core M R i 2≤2) ∨
    (∃i:T,pair M R i ∧ core M R i 1+core M R i 2=3 ∧
      core M R (i+1) 1+core M R (i+1) 2=3) ∨ reduced M R

set_option synthInstance.maxSize 1024 in
instance check_sharp (M R:T→T) : Decidable (sharp M R) := by
  unfold sharp pair bigger openRay reduced forkRow
  infer_instance

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem check_sharp_all : ∀u v w a b c:T, sharp (triple u v w) (triple a b c) := by decide

#print axioms check_sharp_all

end Torus.Pencil.Trio
