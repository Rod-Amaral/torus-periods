import TorusFivePinInvoice
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


variable {A N:ℕ} {Z:ℕ→ℤ} {k:ZMod 3}

def tip (j k:T) (x:ℕ) := put j (put k x)
def kernelRow (a:ℕ) (z:ℕ→ℤ) (i j k:T) := shift a (child (child z i) j) k

variable (h:Duo A N Z a n (child z i) j k t)
include h

theorem Duo.weak (hz:Lip 3 z) (B:Prefix 3 (a+6) 2 z) (p:Invoice a n z)
    (bound:∀x<3^(a+3),cross (a+5) 2 1 z i (tip j k x)+cross (a+5) 2 2 z i (tip j k x)
      ≤ 2*3^(a+3)) : Weak (a+1) n (kernelRow a z i j k) := by
  intro x hx d hd le s ns
  have H:=h.win.valid
  obtain ⟨r,R⟩:=(H.restrict j).slot h.active h.ne h.same
  have G:=(R x hx).branch H
  have X:=put_lt j (put_lt k hx)
  have w:load (a+6) 0 r z (put i (put j (put k x)))=0:=by
    rw [in_prefix hz (B.lower (by decide:0+1≤2)) i X G.1,G.2.1,mul_zero]
  have v:=p _ (put_lt i X) r G.1 w d hd le s ns
  have L (r:T) (w:r≠0):=h.cash (d:=0) hx w (by omega)
  have M (r:T) (w:r≠0):=h.cash (d:=1) hx w (by omega)
  rw [in_prefix hz B i X (by decide:(1:T)≠0),in_prefix hz B i X (by decide:(2:T)≠0),
    load_step hz (d:=2),load_step hz (d:=2),L 1 (by decide),L 2 (by decide),
    M 1 (by decide),M 2 (by decide)] at v
  have D:=(Nat.mul_le_mul_left 3 (gap_shift (Lip.sub (H.restrict j).lip k) h.ready hx d s)).trans
    (gap_branch (H.restrict j).lip k (a+3) (d+1) x s)
  have C:=(Nat.mul_le_mul_left 3 D).trans (gap_branch H.lip j (a+4) (d+1) (put k x) s)
  have F:=(Nat.mul_le_mul_left 3 C).trans (gap_branch hz i (a+5) (d+1) (put j (put k x)) s)
  change 3*(3*(3*gap (a+3) d s (kernelRow a z i j k) x)) ≤
    gap (a+6) (d+1) s z (put i (put j (put k x))) at F
  have E:=bound x hx
  unfold tip at E
  rw [pow_succ' 3 (a+4),pow_succ' 3 (a+3)] at v
  rw [pow_succ' 3 (a+2)] at v E
  rw [show a+1+2=a+3 from rfl,show a+1+1=a+2 from rfl,early]
  unfold kernelRow at F ⊢
  have pos:=Nat.pow_pos (prime 3).pos (n:=a+2)
  omega

#print axioms Duo.weak

end Torus.Pencil.Trio.Deeper
