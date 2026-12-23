import TorusFiveArborNext
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

set_option synthInstance.maxSize 5000
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
/-- A terminal level may combine the last two units. -/
def terminalRate (n:ℕ) : ℕ:=if n=3 then 2 else n

theorem terminal_reserve : ∀a b c:Type6,∀x y z:Fin 4,
    flex (key a b c) (low3 x y z) (mid3 x y z) (high3 x y z)=true →
    terminalRate (later a b c y z) ≤ x.val:=by decide +kernel

#print axioms terminal_reserve

end Torus.Pencil.Fuse.Arbor
