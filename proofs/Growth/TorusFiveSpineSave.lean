import TorusFiveSpineGap
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


def Save (a b:ℕ) (z:ℕ→ℤ) := ∀x<3^(a+2),2*3^a+postponed (a+2) b z x≤early (a+2) z x

theorem saved (h:Feasible 3 (a+4) (2*(a+4)+1) z) (flat:¬Active (root 3 z))
    (y:Active (root 3 (child z l))) (il:i≠l) : Save (a+1) (a+4) (child z i) := by
  intro x hx
  obtain ⟨j,w,_,rfl⟩:=breakdown hx
  have B:=initial h (put_lt i hx)
  have f:=delayed_branch h.lip i (a+3) (a+4) (put j w)
  have g:=Nat.mul_le_mul_right (3^(a+2)) (neighbor_cap h flat y il j)
  rw [add_mul,one_mul] at g
  rw [early,low_clear h.lip flat (by decide:(1:T)≠0),low_clear h.lip flat (by decide:(2:T)≠0),
    load_step h.lip (d:=1),load_step h.lip (d:=1),scale_cross h.lip flat,scale_cross h.lip flat,
    pow_succ' 3 (a+2)] at B
  rw [show a+3+1=a+4 from rfl] at f
  rw [show a+1+2=a+3 from rfl,early]
  rw [pow_succ' 3 (a+1)] at B g
  omega

theorem Save.move (u:Save (a+1) b z) (hz:Lip 3 z)
    (B:Prefix 3 (a+3) 2 z) (i:T) : Save a b (child z i) := by
  intro x hx
  have g:=u _ (put_lt i hx)
  rw [show a+1+2=a+3 from rfl,steps hz B i hx,pow_succ'] at g
  have f:=delayed_branch hz i (a+2) b x
  rw [show a+2+1=a+3 from rfl] at f
  omega

#print axioms saved

end Torus.Pencil.Trio.Deeper
