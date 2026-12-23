import TorusFiveTrioRoom
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


theorem projected (H:Label z) (h:Feasible 3 4 9 z) (flat:¬Active (root 3 z))
    (act:Active (root 3 (child z i))) (hx:x<3^2) (nr:r≠0)
    (pos:0<core (frequent H) (single H) i r) :
    load 4 1 r z (put i (put (H.A i) x))=core (frequent H) (single H) i r*9 := by
  have E:cross 1 1 r z i (H.A i).val≠0:=by
    rw [H.cross h.lip flat];exact pos.ne'
  have u:=no_internal (a:=1) (n:=6) h flat nr E act hx
  rw [projection (a:=2) (n:=7) H h flat,u,mul_zero,add_zero]
  rfl

theorem no_flat_uniform (h:Feasible 3 4 9 z) (flat:¬Active (root 3 z))
    (act:∀i:T,Active (root 3 (child z i))) : False := by
  obtain ⟨H⟩:=label_exists h act
  obtain ⟨i,⟨u,v⟩,le⟩:=(H.result h flat).1
  have f:cross 1 1 1 z i (H.A i).val≠0:=by rw [H.cross h.lip flat];exact u.ne'
  have sub:=h.restrict i
  have w:=sub.restrict (H.A i)
  have q:=no_second sub.lip sub.free (act i) (H.A i)
  have q':=forbid_lower (a:=1) (n:=6) h flat one_ne_zero f (act i)
  have c:=w.cut q
  have d:=Shortfall.restore w.lip q (Shortfall.restore c.lip q' (nine (c.cut q')))
  obtain ⟨x,hx,V⟩:=d
  change 15≤3*waste 3 2 4 (child (child z i) (H.A i)) x at V
  change x<3^2 at hx
  obtain ⟨s,ns,g⟩:=unit_gap H h (act i) (j:=H.A i) rfl hx
  have L:=room_group h hx ns q q'
  have E:=(show 27≤gap 4 0 s z (put i (put (H.A i) x)) from g).trans
    (le_room h _ (w:=(0,s)) (allowed_iff.mpr ⟨by decide,.inl ns⟩))
  dsimp only [room] at E L
  rw [projected H h flat (act i) hx (by decide) u,projected H h flat (act i) hx (by decide) v] at L
  omega

#print axioms no_flat_uniform

end Torus.Pencil.Trio
