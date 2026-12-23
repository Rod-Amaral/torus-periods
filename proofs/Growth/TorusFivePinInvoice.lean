import TorusFivePinDuo
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


def Invoice (a n:ℕ) (z:ℕ→ℤ) := ∀x<3^(a+6),∀r:T,r≠0→load (a+6) 0 r z x=0→
    ∀d:ℕ,2≤d→d≤n+3→∀s:T,d=n+3 ∨ s≠0→
    2*3^(a+5) + gap (a+6) (d+1) s z x ≤ load (a+6) 1 (1:T) z x + load (a+6) 1 (2:T) z x +
      load (a+6) 2 (1:T) z x + load (a+6) 2 (2:T) z x

theorem invoice_start (h:Feasible 3 (a+6) (2*(a+6)+1) z) : Invoice a (a+2) z := by
  intro x hx r nr w d hd le s ns
  obtain ⟨t,nt,ne⟩:=(by decide:∀s:T,∃t:T,t≠0 ∧ t≠s) s
  have g:=seven (a:=a+2) h hx nr w hd le ns nt (fun _=>ne)
  have f:=gapBound (a:=a+2) h x (w:=(d+1,s))
    (allowed_iff.mpr ⟨by omega,ns.symm.imp_right (by omega)⟩)
  dsimp only at f
  rw [show a+2+4=a+6 from rfl,show a+2+3=a+5 from rfl] at g
  rw [show a+2+4=a+6 from rfl] at f
  omega

theorem Invoice.move (u:Invoice (a+1) n z) (hz:Lip 3 z)
    (B:Prefix 3 (a+7) 3 z) (i:T) : Invoice a n (child z i) := by
  intro x hx r nr e d hd le s ns
  have w:load (a+7) 0 r z (put i x)=0:=by
    rw [in_prefix hz (B.lower (by decide:0+1≤3)) i hx nr,e,mul_zero]
  have g:=u _ (put_lt i hx) r nr w d hd le s ns
  have L:=B.lower (by decide:1+1≤3)
  rw [show a+1+6=a+7 from rfl,show a+1+5=a+6 from rfl,
    in_prefix hz L i hx (by decide:(1:T)≠0),in_prefix hz L i hx (by decide:(2:T)≠0),
    in_prefix hz B i hx (by decide:(1:T)≠0),in_prefix hz B i hx (by decide:(2:T)≠0),
    pow_succ' 3 (a+5)] at g
  have f:=gap_branch hz i (a+6) (d+1) x s
  rw [show a+6+1=a+7 from rfl] at f
  omega

#print axioms Invoice.move

end Torus.Pencil.Trio.Deeper
