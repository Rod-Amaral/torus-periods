import TorusFiveTrioWall
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


theorem room_single (h:Feasible 3 4 9 z) (hx:x<3^2) (ns:s≠0) (nr:r≠0)
    (q:Quiet 3 2 (child (child z i) j))
    (q':Quiet 3 2 (Torus.Tree.cut 3 2 (child (child z i) j))) :
    let y:=put i (put j x)
    room z y (0,s)+room z y (1,r)+3*(3*waste 3 2 4 (child (child z i) j) x) ≤ 81 := by
  have g:=room_group h hx ns q q'
  rcases cases3 r with e|e|e
  · contradiction
  · subst r; dsimp only at g ⊢;omega
  subst r;dsimp only at g ⊢;omega

theorem no_one (h:Feasible 3 4 9 z) (flat:¬Active (root 3 z))
    (act:Active (root 3 (child z i))) (tj:t≠j) (same:color z i t=color z i j) (nr:r≠0)
    (e:cross 1 1 r z i j.val=1) : False := by
  have f:cross 1 1 r z i j.val≠0:=by omega
  have sub:=h.restrict i
  have w:=sub.restrict j
  have q:=no_second sub.lip sub.free act j
  have q':=forbid_lower (a:=1) (n:=6) h flat nr f act
  have c:=w.cut q
  have d:=Shortfall.restore w.lip q (Shortfall.restore c.lip q' (nine (c.cut q')))
  obtain ⟨x,hx,V⟩:=d
  change 15≤3*waste 3 2 4 (child (child z i) j) x at V
  change x<3^2 at hx
  obtain ⟨s,S⟩:=sub.slot act tj same
  have G:=(S x hx).branch h
  have L:=room_single h hx G.1 nr q q'
  have l:load 4 1 r z (put i (put j x))=9:=by
    rw [load_step h.lip,scale_cross h.lip flat,e,no_internal (a:=1) (n:=6) h flat nr f act hx]
    decide
  dsimp only [room] at L
  rw [G.2.1,l] at L
  omega

#print axioms no_one

end Torus.Pencil.Trio
