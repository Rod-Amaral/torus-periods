import TorusFivePinAll
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


def heads (m t c:T) (allSame:Bool) := if m=c then (if allSame then 6 else 5) else
  if t=c then (if allSame then 3 else 4) else (0:ℕ)

def unified (M R:T→T) (m t:T) :=
  ∀i:T,M i=m ∧ R i=t ∧ core M R i 1=1 ∧ core M R i 2=1

def divided (M R:T→T) (m:T) :=
  ∃i:T,pair M R i ∧ M i=m ∧ core M R i 1+core M R i 2=3 ∧
    core M R (i+1) 1+core M R (i+1) 2=3

def coded (M R:T→T) :=
  (∀i:T,M i≠R i) → (∀i:T,core M R i 1≤2 ∧ core M R i 2≤2 ∧ ray M R i (R i) 1≤2 ∧ ray M R i (R i) 2≤2) →
  ∃m t:T,∃b:Bool,m≠t ∧ (∀c:T,quantity M R c=heads m t c b) ∧
    (b=true → unified M R m t) ∧ (b=false → divided M R m)

set_option synthInstance.maxSize 4096 in
instance check_coded (M R:T→T) : Decidable (coded M R) := by
  unfold coded unified divided pair bigger openRay
  infer_instance

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8192 in
theorem coded_all : ∀u v w a b c:T, coded (triple u v w) (triple a b c) := by decide

theorem codes (M R:T→T) : coded M R := by
  have g:=coded_all (M 0) (M 1) (M 2) (R 0) (R 1) (R 2)
  rwa [recode,recode] at g
#print axioms codes

end Torus.Pencil.Trio.Deeper
