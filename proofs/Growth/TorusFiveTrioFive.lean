import TorusFiveTrioLimit
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


def oneIf (x y:T) : ℕ := if x=y then 1 else 0

def col0 (c d e x r:T) := oneIf c (x+r)+oneIf d (x+r)+oneIf e (x-r)
def col1 (a b e x r:T) := oneIf e (x+r)+(oneIf a (x-r)+oneIf b (x-r))
def col2 (a b c d x r:T) := oneIf a (x+r)+oneIf b (x+r)+(oneIf c (x-r)+oneIf d (x-r))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem incompatible : ∀a b c d e:T,(∀r:T, col2 a b c d e r≤3 ∧
    col0 c d e a r%3=col0 c d e b r%3 ∧
    col0 c d e a r%3=col1 a b e c r%3 ∧
    col0 c d e a r%3=col1 a b e d r%3) → False := by decide

def next (z:ℕ→ℤ) (i j:T) := ((child z i j.val/3:ℤ):T)

theorem read_next (z:ℕ→ℤ) (i j:T) : child z i j.val =
    ((color z i j).val:ℤ)+3*(child z i j.val/3) := by
  have v:((color z i j).val:ℤ)=child z i j.val%3:=by
    unfold color root
    simpa using ZMod.val_intCast (n:=3) (child z i j.val)
  rw [v,Int.emod_add_mul_ediv]

#print axioms incompatible

end Torus.Pencil.Trio
