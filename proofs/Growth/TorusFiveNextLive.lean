import TorusFiveNextEmpty
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


theorem twin_live (h:Feasible 3 (a+4) (2*(a+4)+1) z) (flat:¬Active (root 3 z))
    (y:Active (root 3 (child z i))) (tj:t≠j) (same:color z i t=color z i j) :
    ¬Quiet 3 (a+2) (Torus.Tree.cut 3 (a+2) (child (child z i) j)) := by
  intro q'
  have sub:=h.restrict i
  have w:=sub.restrict j
  have q:=no_second sub.lip sub.free y j
  have d:Shortfall 3 (a+1) (a+4) 5 (child (child z i) j):=by
    apply ternary_short
    rw [show a+2+(a+4+1)=2*a+7 by omega]
    exact w
  obtain ⟨x,hx,V⟩:=d
  change 5*3^(a+1)≤3*waste 3 (a+2) (a+4) (child (child z i) j) x at V
  change x<3^(a+2) at hx
  obtain ⟨s,S⟩:=sub.slot y tj same
  have G:=(S x hx).branch h
  have L:=groupBound (a:=a) h hx G.1 q q'
  have g (r:T) (nr:r≠0) : load (a+4) 1 r z (put i (put j x))=
      3*cross (a+2) 1 r (child z i) j x:=by
    rw [load_step h.lip,scale_cross h.lip flat,twin_clear h flat y tj same nr,
      load_step sub.lip,shift_load w.lip q 0 r hx,q' x hx r (mem_units.mpr nr)]
    simp
  have b:=only_sum sub.lip y tj same x (a+2)
  dsimp only [freePart] at L
  rw [G.2.1,g 1 (by decide),g 2 (by decide)] at L
  rw [pow_succ' 3 (a+3),pow_succ' 3 (a+2)] at L
  rw [pow_succ' 3 (a+1)] at b L
  have P:=Nat.pow_pos (by decide:0<3) (n:=a+1)
  omega

#print axioms twin_live

end Torus.Pencil.Trio
