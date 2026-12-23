import TorusFiveTailRound
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


variable {A N:ℕ} {Z:ℕ→ℤ} {k c:ZMod 3} {f:ℕ→ZMod 3}

def six (a:ℕ) (z:ℕ→ℤ) (x:ℕ) :=
   load a 1 (1:T) z x + load a 1 (2:T) z x +
   load a 2 (1:T) z x + load a 2 (2:T) z x +
   load a 3 (1:T) z x + load a 3 (2:T) z x

def Cover (a:ℕ) (z:ℕ→ℤ) := ∀x<3^(a+7),∀r:T,r≠0→load (a+7) 0 r z x=0→
    4*3^(a+6) ≤ six (a+7) z x

theorem cover_start (h:Feasible 3 (a+7) (2*(a+7)+1) z) : Cover a z:=by
  intro x hx r nr w
  have v:=seven (a:=a+3) (d:=2) (s:=1) (t:=2) h hx nr w le_rfl (by omega)
    (.inr (by decide)) (by decide) (fun _=>by decide)
  dsimp only [freePart] at v
  rw [show a+3+4=a+7 from rfl,show a+3+3=a+6 from rfl,show 2+1=3 by decide] at v
  unfold six
  omega

theorem Cover.charge (u:Cover (a+1) z) (hz:Lip 3 z)
    (B:Prefix 3 (a+8) 3 z) (i:T) (hx:x<3^(a+7)) (nr:r≠0) (e:load (a+7) 0 r (child z i) x=0) :
    4*3^(a+7) ≤ 3*six (a+7) (child z i) x+cross (a+7) 3 1 z i x+cross (a+7) 3 2 z i x:=by
  have w:load (a+8) 0 r z (put i x)=0:=by
    rw [in_prefix hz (B.lower (by decide:0+1≤3)) i hx nr,e,mul_zero]
  have g:=u _ (put_lt i hx) r nr w
  have L:=B.lower (by decide:1+1≤3)
  rw [show a+1+7=a+8 from rfl,show a+1+6=a+7 from rfl,six,
    in_prefix hz L i hx (by decide:(1:T)≠0),in_prefix hz L i hx (by decide:(2:T)≠0),
    in_prefix hz B i hx (by decide:(1:T)≠0),in_prefix hz B i hx (by decide:(2:T)≠0),
    load_step hz (d:=3),load_step hz (d:=3)] at g
  unfold six
  omega

theorem no_outside (B:Prefix 3 (a+1) (d+1) z) (i:T) (hx:x<3^a) (nr:r≠0) :
    cross a d r z i x=0:=by
  apply sum_eq_zero
  intro l _
  apply sum_eq_zero
  intro y hy
  apply ite_eq_right
  rintro ⟨li,w⟩
  exact (match_fixed nr li w).2 (B _ (put_lt i hx) _ (put_lt l (mem_range.mp hy)))

theorem Cover.move (u:Cover (a+1) z) (hz:Lip 3 z)
    (B:Prefix 3 (a+8) 4 z) (i:T) : Cover a (child z i):=by
  intro x hx r nr e
  have g:=u.charge hz (B.lower (by decide)) i hx nr e
  rw [no_outside B i hx (by decide:(1:T)≠0),no_outside B i hx (by decide:(2:T)≠0),
    pow_succ' 3 (a+6)] at g
  omega

theorem Bill.down (u:Bill (a+1) n 0 z) (hz:Lip 3 z)
    (B:Prefix 3 (a+7) 3 z) (i:T) : Bill a n 0 (child z i):=by
  exact u.move (b:=0) hz (B.lower (by decide)) i (fun _ hx=>by
    rw [no_outside B i hx (by decide:(1:T)≠0),no_outside B i hx (by decide:(2:T)≠0)]
    simp)

#print axioms Cover.move
#print axioms Bill.down

end Torus.Pencil.Trio.Deeper
