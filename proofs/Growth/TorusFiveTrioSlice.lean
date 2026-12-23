import TorusFiveTrioOutlier
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


def Small (z:ℕ→ℤ) := ¬ Shortfall 3 2 3 7 z

def slice (z:ℕ→ℤ) (i:T) := Torus.Tree.cut 3 3 (child z i)

theorem slice_feasible (h:Feasible 3 4 9 z) (v:Active (root 3 z)) (i:T) :
    Feasible 3 3 7 (slice z i) :=
  (h.restrict i).cut (no_second h.lip h.free v i)

theorem slice_small (h:Feasible 3 4 9 z) (v:Active (root 3 z)) (li:l≠i)
    (e:root 3 z l=root 3 z i) : Small (slice z i) := by
  intro u
  have q:=no_second h.lip h.free v i
  have t:=Shortfall.active h v li e (Shortfall.restore (Lip.sub h.lip i) q u)
  have := t.bound h
  omega

theorem small_flat (h:Feasible 3 3 7 z) (w:Small z) : ¬Active (root 3 z) := by
  intro v
  obtain ⟨i,l,li,e⟩:=h.duplicate (by decide)
  exact w (Shortfall.active h v li e ((h.restrict i).short2 (a:=0) (b:=3) (by decide)))

theorem small_not_all (h:Feasible 3 3 7 z) (w:Small z) :
    ¬∀i:T,Active (root 3 (child z i)) := by
  intro act
  exact w (Shortfall.flat (a:=0) (n:=4) (b:=3) (k:=3) (by decide)
    h (small_flat h w) act (by decide) (fun i j=>
      ((h.restrict i).restrict j).short1 (by decide)))

theorem small_live (h:Feasible 3 3 7 z) (w:Small z) (i:T) : ¬Quiet 3 2 (child z i) := by
  intro q
  exact w (Shortfall.exit h (not_quiet (a:=1) (by decide) ⟨h.lip,h.free⟩)
    (small_flat h w) q ((h.restrict i).short2 (a:=0) (b:=3) (by decide)))

#print axioms slice_small
#print axioms small_live

end Torus.Pencil.Trio
