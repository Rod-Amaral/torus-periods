import TorusFiveShadeAll
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


def Weak (a n:ℕ) (z:ℕ→ℤ) := ∀x<3^(a+2),∀d:ℕ,2≤d→d≤n+3→∀r:T,d=n+3 ∨ r≠0→
    5*3^(a+1)+3*gap (a+2) d r z x < 3*early (a+2) z x

def Pin (a:ℕ) (z:ℕ→ℤ) (s:T) :=
  ∀x<3^(a+2),load (a+2) 1 s z x<3^(a+1)

theorem Pin.move (u:Pin (a+1) z s) (hz:Lip 3 z) (i:T) : Pin a (child z i) s := by
  intro x hx
  have g:=u _ (put_lt i hx)
  rw [load_step hz,pow_succ' 3 (a+1)] at g
  omega

theorem Weak.move (u:Weak (a+1) n z) (hz:Lip 3 z)
    (B:Prefix 3 (a+3) 2 z) (i:T) : Weak a n (child z i) := by
  intro x hx d hd le r nr
  have g:=u _ (put_lt i hx) d hd le r nr
  rw [show a+1+2=a+3 from rfl,steps hz B i hx,pow_succ' 3 (a+1)] at g
  have l:=gap_branch hz i (a+2) d x r
  rw [show a+2+1=a+3 from rfl] at l
  omega

theorem Weak.flat (u:Weak 0 n z) (h:Feasible 3 2 (n+6) z) (ns:s≠0) (p:Pin 0 z s) :
    ¬Active (root 3 z) := by
  intro act
  obtain ⟨i,l,li,e⟩:=h.duplicate (by decide)
  have q:=no_second h.lip h.free act i
  have q':=quiet_level (h.restrict i) q ns (by
    intro x hx
    have g:=p _ (put_lt i hx)
    norm_num at g
    rw [load_step h.lip] at g
    norm_num
    omega)
  obtain ⟨x,hx,d,hd,le,r,nr,g⟩:=late_one (h.restrict i) q q'
  have F:=gap_branch h.lip i 1 d x r
  obtain ⟨v,V⟩:=h.slot act li e
  have E:=(V x hx).2.1
  have w:=u _ (put_lt i hx) d hd le r (.inr nr)
  have m (r:T) (nr:r≠0) :
      load 2 1 r z (put i x)=cross 1 1 r z i x:=by
    rw [load_step h.lip,shift_load (Lip.sub h.lip i) q 0 r hx,q' x hx r (mem_units.mpr nr)]
    simp
  have c:=only_sum h.lip act li e x 1
  have A:=load_any (d:=0) (r:=(1:T)) h.free (put_lt i hx) (by decide)
  have B:=load_any (d:=0) (r:=(2:T)) h.free (put_lt i hx) (by decide)
  norm_num [early] at w A B E F c
  rw [m 1 (by decide),m 2 (by decide)] at w
  rcases (by decide:∀r:T,r≠0→ r=1 ∨ r=2) v (V x hx).1 with rfl|rfl <;> omega
#print axioms Weak.flat

end Torus.Pencil.Trio.Deeper
