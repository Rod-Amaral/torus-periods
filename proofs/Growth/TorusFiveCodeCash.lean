import TorusFiveCodeBranch
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


theorem late_one (h:Feasible 3 1 5 z) (q:Quiet 3 1 z)
    (q':Quiet 3 1 (Torus.Tree.cut 3 1 z)) :
    ∃x<3^1,∃d:ℕ,2≤d ∧ d≤3 ∧ ∃r:T,r≠0 ∧ 1≤gap 1 d r z x := by
  have H:Feasible 3 (0+1) (0+1+(1+1)) (Torus.Tree.cut 3 1 (Torus.Tree.cut 3 1 z)):=
    (h.cut q).cut q'
  obtain ⟨k,w⟩:=H.walk (by decide)
  obtain ⟨x,hx,S,c,f⟩:=w.empty (by decide) H
  obtain ⟨⟨d,r⟩,hd⟩:=card_pos.mp (c.symm ▸ w.positive : 0<S.card)
  obtain ⟨le,t⟩:=f _ hd
  refine ⟨x,hx,d+1+1,by omega,by omega,r,t.1,?_⟩
  exact t.gap.trans ((gap_shift (h.cut q).lip q' hx d r).trans (gap_shift h.lip q hx _ r))

theorem funded.early_high (B:funded z) (h:Feasible 3 3 7 z)
    (act:Active (root 3 (child z i))) (tj:t≠j) (same:color z i t=color z i j)
    (q':Quiet 3 1 (Torus.Tree.cut 3 1 (child (child z i) j))) :
    ∃x<3^1, 18≤load 3 1 (1:T) z (put i (put j x))+load 3 1 (2:T) z (put i (put j x)) := by
  have sub:=h.restrict i
  have q:=no_second sub.lip sub.free act j
  obtain ⟨x,hx,d,hd,le,r,nr,g⟩:=late_one (sub.restrict j) q q'
  have p:=put_lt i (put_lt j hx)
  obtain ⟨s,S⟩:=sub.slot act tj same
  have G:=(S x hx).branch h
  have Q:=B _ p d hd le r (.inr nr)
  have L:=((Nat.mul_le_mul_left 3 (gap_branch sub.lip j 1 d x r)).trans
    (gap_branch h.lip i 2 d (put j x) r))
  have a:=load_any (d:=0) (r:=(1:T)) h.free p (by decide)
  have b:=load_any (d:=0) (r:=(2:T)) h.free p (by decide)
  refine ⟨x,hx,?_⟩
  unfold early at Q
  have u:=G.2.1
  norm_num at L a b u
  rcases (by decide:∀r:T,r≠0→ r=1 ∨ r=2) s G.1 with rfl|rfl <;> omega

theorem funded.low_cross (B:funded z) (h:Feasible 3 3 7 z) (flat:¬Active (root 3 z))
    (act:Active (root 3 (child z i))) (tj:t≠j) (same:color z i t=color z i j)
    (nr:r≠0) (f:cross 1 1 r z i j.val≠0) : 3≤cross 1 1 r z i j.val := by
  obtain ⟨x,hx,g⟩:=B.early_high h act tj same (forbid_lower (a:=0) (n:=4) h flat nr f act)
  have w:=no_internal (a:=0) (n:=4) h flat nr f act hx
  have k:load 3 1 r z (put i (put j x))=cross 1 1 r z i j.val*3:=by
    rw [load_step h.lip,scale_cross h.lip flat,w]
    simp
  have a:=load_any (d:=1) (r:=(1:T)) h.free (put_lt i (put_lt j hx)) (by decide)
  have b:=load_any (d:=1) (r:=(2:T)) h.free (put_lt i (put_lt j hx)) (by decide)
  norm_num at a b
  rcases (by decide:∀r:T,r≠0→ r=1 ∨ r=2) r nr with rfl|rfl <;> omega

#print axioms funded.low_cross

end Torus.Pencil.Trio
