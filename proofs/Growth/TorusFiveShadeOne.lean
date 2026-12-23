import TorusFiveShadeBill
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


variable (P:Block a b z)
include P

theorem Block.require (act:Active (root 3 (child z i)))
    (tj:t≠j) (e:color z i t=color z i j) (nr:r≠0) (f:0<cross 1 1 r z i j.val) :
    2≤cross 1 1 r z i j.val ∧
    (0<cross 1 1 1 z i j.val → 0<cross 1 1 2 z i j.val →
    5≤cross 1 1 1 z i j.val + cross 1 1 2 z i j.val) := by
  have h:Feasible 3 (a+4) (a+b+2+3) z:=by rw [show a+b+2+3=b+5+a by omega];exact P.ok
  obtain ⟨x,hx,L⟩:=P.need act tj e (forbid_lower (a:=a+1) h P.flat nr f.ne' act)
  have m (s:T) (ns:s≠0) (g:0<cross 1 1 s z i j.val) :
      load (a+4) 1 s z (put i (put j x))=cross 1 1 s z i j.val*3^(a+2):=by
    rw [load_step h.lip,scale_cross h.lip P.flat,no_internal (a:=a+1) h P.flat ns g.ne' act hx,
      mul_zero,add_zero]
  have pos:=Nat.pow_pos (by decide:0<3) (n:=a+2)
  constructor
  · have A:=load_any (d:=1) (r:=(1:T)) h.free (put_lt i (put_lt j hx)) (by decide)
    have E:=load_any (d:=1) (r:=(2:T)) h.free (put_lt i (put_lt j hx)) (by decide)
    rw [show a+3+1=a+4 from rfl,pow_succ' 3 (a+2)] at A E
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [←m r nr f]
    rcases (by decide:∀r:T,r≠0→ r=1 ∨ r=2) r nr with rfl|rfl <;> omega
  intro u v
  rw [m 1 (by decide) u,m 2 (by decide) v,←add_mul] at L
  exact Nat.le_of_mul_le_mul_right L pos

theorem Block.inactive : ∃i:T,¬Active (root 3 (child z i)) := by
  by_contra! act
  have h:Feasible 3 (a+4) (a+b+2+3) z:=by rw [show a+b+2+3=b+5+a by omega];exact P.ok
  obtain ⟨H⟩:=label_exists h act
  obtain ⟨i,⟨u,v⟩,le⟩:=(H.result h P.flat).1
  have Tp (r:T) (g:0<core (frequent H) (single H) i r) :
      0<cross 1 1 r z i (H.A i).val:=by rw [H.cross h.lip P.flat];exact g
  have G:=(P.require (act i) (H.diff i) (H.same i) (by decide) (Tp 1 u)).2 (Tp 1 u) (Tp 2 v)
  rw [H.cross h.lip P.flat,H.cross h.lip P.flat] at G
  exact (by decide:¬5≤4) (G.trans le)

#print axioms Block.inactive

end Torus.Pencil.Trio.Deeper
