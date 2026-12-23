import TorusFiveTrioBudget
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}

theorem wide_projected (H:Label z) (h:Feasible 3 (a+4) (2*a+9) z) (flat:¬Active (root 3 z))
    (act:Active (root 3 (child z i))) (hx:x<3^(a+2)) (nr:r≠0)
    (pos:0<core (frequent H) (single H) i r) :
    load (a+4) 1 r z (put i (put (H.A i) x))=core (frequent H) (single H) i r*3^(a+2) := by
  have E:cross 1 1 r z i (H.A i).val≠0:=by
    rw [H.cross h.lip flat];exact pos.ne'
  have u:=no_internal (a:=a+1) (n:=2*a+6) h flat nr E act hx
  rw [projection (a:=a+2) (n:=2*a+7) H h flat,u,mul_zero,add_zero]
  rfl

theorem wide_not_all (h:Feasible 3 (a+4) (2*a+9) z) (flat:¬Active (root 3 z))
    (act:∀i:T,Active (root 3 (child z i))) : False := by
  obtain ⟨H⟩:=label_exists h act
  obtain ⟨i,⟨u,v⟩,le⟩:=(H.result h flat).1
  have f:cross 1 1 1 z i (H.A i).val≠0:=by rw [H.cross h.lip flat];exact u.ne'
  have sub:=h.restrict i
  have w:=sub.restrict (H.A i)
  have q:=no_second sub.lip sub.free (act i) (H.A i)
  have q':=forbid_lower (a:=a+1) (n:=2*a+6) h flat one_ne_zero f (act i)
  have d:Shortfall 3 (a+1) (a+4) 5 (child (child z i) (H.A i)):=by
    apply ternary_short
    rw [show a+2+(a+4+1)=2*a+7 by omega]
    exact w
  obtain ⟨x,hx,V⟩:=d
  change 5*3^(a+1)≤3*waste 3 (a+2) (a+4) (child (child z i) (H.A i)) x at V
  change x<3^(a+2) at hx
  obtain ⟨s,ns,g⟩:=unit_gap H h (act i) (j:=H.A i) rfl hx
  have L:=groupBound h hx ns q q'
  have E:=(show 3^(a+3)≤gap (a+4) 0 s z (put i (put (H.A i) x)) from g).trans
    (gapBound h _ (w:=(0,s)) (allowed_iff.mpr ⟨by omega,.inl ns⟩))
  dsimp only [freePart] at E L
  rw [wide_projected H h flat (act i) hx (by decide) u,wide_projected H h flat (act i) hx (by decide) v] at L
  have t:=Nat.mul_le_mul_right (3^(a+2)) le
  rw [add_mul] at t
  rw [pow_succ' 3 (a+3),pow_succ' 3 (a+2)] at L
  have P:=Nat.pow_pos (by decide:0<3) (n:=a+1)
  rw [pow_succ' 3 (a+2)] at E
  rw [pow_succ' 3 (a+1)] at t L E
  omega

#print axioms wide_not_all
end Torus.Pencil.Trio
