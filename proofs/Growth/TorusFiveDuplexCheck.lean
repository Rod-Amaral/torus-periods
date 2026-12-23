import TorusFiveDuplexProfile
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


def levels (F:T→T→ℕ) (i c r:T) := F (i+1) (c+r) + F (i-1) (c-r)

def contest (F:T→T→ℕ) (i m:T) (b:Bool) :=
  ∃r:T,r≠0 ∧ (if b then 0<levels F i m r else 3<levels F i m 1 ∧ 3<levels F i m 2) ∧
    ∃l c:T,0<F l c ∧ levels F i m r<levels F l c r

def loses (m t u v w y:T) (p q s:Bool) :=
  m≠t → u≠v → w≠y →
    let F:=fun i c:T=>if i=0 then heads m t c p else if i=1 then heads u v c q else heads w y c s
    (∀i c:T,0<F i c→levels F i c 1≤9 ∧ levels F i c 2≤9) →
    contest F 0 m p ∨ contest F 1 u q ∨ contest F 2 w s

set_option synthInstance.maxSize 4096 in
instance check_loses (m t u v w y:T) (p q s:Bool) : Decidable (loses m t u v w y p q s) := by
  unfold loses contest
  dsimp only
  infer_instance

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 24000 in
theorem loses_all : ∀m t u v w y:T,∀p q s:Bool, loses m t u v w y p q s := by decide

#print axioms loses_all

end Torus.Pencil.Trio.Deeper
