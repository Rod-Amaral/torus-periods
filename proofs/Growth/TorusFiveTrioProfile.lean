import TorusFiveSlackFlat
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


def triple (u v w:T) (i:T) : T := if i=0 then u else if i=1 then v else w

def weight (u v x:T) : ℕ := if u=x then 2 else if v=x then 1 else 0

def ray (M R:T→T) (i x r:T) : ℕ :=
  weight (M (i+1)) (R (i+1)) (x+r) + weight (M (i-1)) (R (i-1)) (x-r)

def core (M R:T→T) (i r:T) := ray M R i (M i) r

def openRay (M R:T→T) (i:T) := 0<core M R i 1 ∧ 0<core M R i 2

def bigger (M R:T→T) (i r:T) :=
  ∃l:T,core M R i r < ray M R l (R l) r

def rich (M R:T→T) (i:T) := openRay M R i ∧ bigger M R i 1 ∧ bigger M R i 2

def pair (M R:T→T) (i:T) :=
  M i=M (i+1) ∧ M i=R (i-1) ∧
  openRay M R i ∧ openRay M R (i+1) ∧
  (bigger M R i 1 ∨ bigger M R i 2) ∧ (bigger M R (i+1) 1 ∨ bigger M R (i+1) 2)

def patterns (M R:T→T) :=
  (∀i:T,M i≠R i) → (∀i:T,core M R i 1≤3 ∧ core M R i 2≤3 ∧ ray M R i (R i) 1≤3 ∧ ray M R i (R i) 2≤3) →
  (∃i:T,openRay M R i ∧ core M R i 1+core M R i 2≤4) ∧
    ((∃i:T,rich M R i) ∨ ∃i:T,pair M R i)

set_option synthInstance.maxSize 1024 in
instance check_patterns (M R:T→T) : Decidable (patterns M R) := by
  unfold patterns rich pair bigger openRay
  infer_instance

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem check : ∀u v w a b c:T, patterns (triple u v w) (triple a b c) := by decide

#print axioms check

end Torus.Pencil.Trio
