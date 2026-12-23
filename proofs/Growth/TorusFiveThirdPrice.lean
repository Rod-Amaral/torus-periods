import TorusFiveThirdLedger
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


variable {A N:ℕ} {Z:ℕ→ℤ} {k c:ZMod 3} {f:ℕ→ZMod 3}
variable (h:Duo A N Z a n (child z i) j k t)
include h

theorem Duo.compound (hz:Lip 3 z) (B:Prefix 3 (a+6) 2 z) (p:Bill a n 1 z)
    (hx:x<3^(a+3)) (hd:2≤d) (le:d≤n+3) (ns:d=n+3 ∨ s≠0) (nu:u≠0) :
    2*3^(a+5) + 27*gap (a+3) d s (kernelRow a z i j k) x +
      (if d=2 then 0 else 27*gap (a+3) 2 u (kernelRow a z i j k) x) ≤
    27*early (a+3) (kernelRow a z i j k) x + 3^(a+3) +
       cross (a+5) 2 1 z i (tip j k x) + cross (a+5) 2 2 z i (tip j k x) := by
  have H:=h.win.valid
  obtain ⟨r,R⟩:=(H.restrict j).slot h.active h.ne h.same
  have G:=(R x hx).branch H
  have X:=put_lt j (put_lt k hx)
  have w:load (a+6) 0 r z (put i (put j (put k x)))=0:=by
    rw [in_prefix hz (B.lower (by decide:0+1≤2)) i X G.1,G.2.1,mul_zero]
  have v:=p _ (put_lt i X) r G.1 w d hd le s ns u nu
  have L (r:T) (w:r≠0):=h.cash (d:=0) hx w (by omega)
  have M (r:T) (w:r≠0):=h.cash (d:=1) hx w (by omega)
  rw [in_prefix hz B i X (by decide:(1:T)≠0),in_prefix hz B i X (by decide:(2:T)≠0),
    load_step hz (d:=2),load_step hz (d:=2),L 1 (by decide),L 2 (by decide),
    M 1 (by decide),M 2 (by decide)] at v
  have lifted (d:ℕ) (s:T) : 3*(3*(3*gap (a+3) d s (kernelRow a z i j k) x)) ≤
      gap (a+6) (d+1) s z (put i (put j (put k x))):=by
    have D:=(Nat.mul_le_mul_left 3 (gap_shift (Lip.sub (H.restrict j).lip k) h.ready hx d s)).trans
      (gap_branch (H.restrict j).lip k (a+3) (d+1) x s)
    have C:=(Nat.mul_le_mul_left 3 D).trans (gap_branch H.lip j (a+4) (d+1) (put k x) s)
    have F:=(Nat.mul_le_mul_left 3 C).trans (gap_branch hz i (a+5) (d+1) (put j (put k x)) s)
    change 3*(3*(3*gap (a+3) d s (kernelRow a z i j k) x)) ≤
      gap (a+6) (d+1) s z (put i (put j (put k x))) at F
    exact F

  have T1:=lifted d s
  have T2:=lifted 2 u
  rw [show 2+1=3 by decide] at T2
  unfold early kernelRow tip
  unfold kernelRow at T1 T2
  split_ifs at v ⊢ <;>omega

theorem Duo.thin (hz:Lip 3 z) (B:Prefix 3 (a+6) 2 z) (p:Bill a n 1 z)
    (bound:∀x<3^(a+3),cross (a+5) 2 1 z i (tip j k x)+cross (a+5) 2 2 z i (tip j k x)
      ≤ 3^(a+3)) : Weak (a+1) n (kernelRow a z i j k) := by
  intro x hx d hd le s ns
  have g:=h.compound hz B p hx hd le ns (by decide:(1:T)≠0)
  have e:=bound x hx
  rw [pow_succ' 3 (a+4),pow_succ' 3 (a+3),pow_succ' 3 (a+2)] at g
  rw [pow_succ' 3 (a+2)] at e
  rw [show a+1+2=a+3 from rfl,show a+1+1=a+2 from rfl]
  have pos:=Nat.pow_pos (prime 3).pos (n:=a+2)
  omega

theorem Duo.even (hz:Lip 3 z) (B:Prefix 3 (a+6) 2 z) (p:Bill a n 1 z)
    (bound:∀x<3^(a+3),cross (a+5) 2 1 z i (tip j k x)+cross (a+5) 2 2 z i (tip j k x)
      ≤ 2*3^(a+3)) : Demand a n (kernelRow a z i j k) := by
  intro x hx d hd le s ns u nu
  have g:=h.compound hz B p hx hd le ns nu
  have e:=bound x hx
  rw [pow_succ' 3 (a+4),pow_succ' 3 (a+3),pow_succ' 3 (a+2)] at g
  rw [pow_succ' 3 (a+2)] at e
  split_ifs at g ⊢ <;>omega

#print axioms Duo.thin
#print axioms Duo.even

end Torus.Pencil.Trio.Deeper
