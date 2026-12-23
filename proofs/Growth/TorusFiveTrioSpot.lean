import TorusFiveTrioSpread
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}

theorem wide_group (h:Feasible 3 (a+4) (2*a+9) z) (hx:x<3^(a+2)) (ns:s≠0) (nr:r≠0)
    (q:Quiet 3 (a+2) (child (child z i) j))
    (q':Quiet 3 (a+2) (Torus.Tree.cut 3 (a+2) (child (child z i) j))) :
    let y:=put i (put j x)
    freePart a z y (0,s)+freePart a z y (1,r)+3*(3*waste 3 (a+2) (a+4) (child (child z i) j) x) ≤ 3^(a+4) := by
  have g:=groupBound h hx ns q q'
  rcases cases3 r with e|e|e
  · contradiction
  · subst r; dsimp only at g ⊢;omega
  subst r;dsimp only at g ⊢;omega

theorem wide_no_one (h:Feasible 3 (a+4) (2*a+9) z) (flat:¬Active (root 3 z))
    (act:Active (root 3 (child z i))) (tj:t≠j) (same:color z i t=color z i j) (nr:r≠0)
    (e:cross 1 1 r z i j.val=1) : False := by
  have f:cross 1 1 r z i j.val≠0:=by omega
  have sub:=h.restrict i
  have w:=sub.restrict j
  have q:=no_second sub.lip sub.free act j
  have q':=forbid_lower (a:=a+1) (n:=2*a+6) h flat nr f act
  have d:Shortfall 3 (a+1) (a+4) 5 (child (child z i) j):=by
    apply ternary_short
    rw [show a+2+(a+4+1)=2*a+7 by omega]
    exact w
  obtain ⟨x,hx,V⟩:=d
  change 5*3^(a+1)≤3*waste 3 (a+2) (a+4) (child (child z i) j) x at V
  change x<3^(a+2) at hx
  obtain ⟨s,S⟩:=sub.slot act tj same
  have G:=(S x hx).branch h
  have L:=wide_group h hx G.1 nr q q'
  have l:load (a+4) 1 r z (put i (put j x))=3^(a+2):=by
    rw [load_step h.lip,scale_cross h.lip flat,e,no_internal (a:=a+1) (n:=2*a+6) h flat nr f act hx]
    simp
  dsimp only [freePart] at L
  rw [G.2.1,l] at L
  rw [pow_succ' 3 (a+3),pow_succ' 3 (a+2),pow_succ' 3 (a+1)] at L
  have P:=Nat.pow_pos (by decide:0<3) (n:=a+1)
  omega

#print axioms wide_no_one
end Torus.Pencil.Trio
