import TorusFiveDepthLower
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


variable {A N:ℕ} {Z:ℕ→ℤ}

structure Core (A N:ℕ) (Z:ℕ→ℤ) (a n:ℕ) (z:ℕ→ℤ) : Prop where
  top:Feasible 3 A N Z
  bound:N≤2*A+1
  sub:Below 3 A N Z (a+3) (n+7+a) z
  live:¬Quiet 3 (a+3) z
  pre:Prefix 3 (a+3) (a+1) z
  room:Room a n z

theorem Core.move (g:Core A N Z (a+1) n z) (i:T) : Core A N Z a n (child z i) :=
  ⟨g.top,g.bound,g.sub.branch i,Below.no_exit (by decide) g.top g.bound g.sub g.live g.pre.flat i,
    lower_prefix (g.sub.valid g.top).lip g.pre i,
    g.room.child_ok (g.sub.valid g.top).lip (g.pre.lower (by omega)) i⟩

theorem Core.long (g:Core A N Z a n z) : Prefix 3 (a+3) (a+2) z := by
  induction a generalizing z with
  | zero=>
    have h:Feasible 3 3 (n+7) z:=g.sub.valid g.top
    have l:Live z:=Below.no_exit (by decide) g.top g.bound g.sub g.live g.pre.flat
    have c:funded n z:=g.room
    exact h.live_join g.pre.flat l (fun i=>
      fixed_low (Lip.sub h.lip i) (c.flat_all h g.pre.flat l i) 1)
  | succ a ih=>
    exact (g.sub.valid g.top).live_join g.pre.flat (fun i=>(g.move i).live)
      (fun i=>ih (g.move i))

theorem Core.impossible (g:Core A N Z a n z) (b:Next a z) : False := by
  induction a generalizing z with
  | zero=>
    have h:Feasible 3 3 (n+7) z:=g.sub.valid g.top
    have l:Live z:=Below.no_exit (by decide) g.top g.bound g.sub g.live g.pre.flat
    refine Team.impossible (n:=n) (z:=z) ⟨h,g.pre.flat,l,?_,g.room,b⟩
    intro i f j
    have v:=Below.no_exit (by decide) g.top g.bound (g.sub.branch i) (l i) f j
    exact Classical.byContradiction fun e=>v
      (all_quiet ((h.restrict i).restrict j).lip e (fun _=>zero_quiet 3 _))
  | succ a ih=>
    exact ih (g.move 0) (b.child_ok (g.sub.valid g.top).lip (g.long.lower (by omega)) 0)

#print axioms Core.impossible

end Torus.Pencil.Trio.Deeper
