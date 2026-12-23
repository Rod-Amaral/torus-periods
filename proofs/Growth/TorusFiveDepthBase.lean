import TorusFiveNextJoin
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}

def funded (n:ℕ) (z:ℕ→ℤ) := ∀x<3^3,∀d:ℕ,2≤d→d≤n+3→∀r:T,d=n+3 ∨ r≠0→
    18 + gap 3 d r z x ≤ early 3 z x

def balanced (n:ℕ) (z:ℕ→ℤ) := ∀x<3^3,∀d:ℕ,2≤d→d≤n+3→∀r:T,d=n+3 ∨ r≠0→
  ∀s:T,s≠0→(d=2→s≠r)→18 + gap 3 d r z x + (9-load 3 2 s z x) ≤ early 3 z x

def pressed (n:ℕ) (z:ℕ→ℤ) (i:T) :=
  ∀ x<3^1,∀d:ℕ,2≤d→d≤n+3→∀r:T,d=n+3 ∨ r≠0→
    3+gap 2 d r z (put i x) ≤ load 2 1 (1:T) z (put i x) + load 2 1 (2:T) z (put i x)

theorem late_one (h:Feasible 3 1 (n+5) z) (q:Quiet 3 1 z)
    (q':Quiet 3 1 (Torus.Tree.cut 3 1 z)) :
    ∃x<3^1,∃d:ℕ,2≤d ∧ d≤n+3 ∧ ∃r:T,r≠0 ∧ 1≤gap 1 d r z x := by
  have H:Feasible 3 (0+1) (0+1+(n+1+1)) (Torus.Tree.cut 3 1 (Torus.Tree.cut 3 1 z)):=
    by rw [show 0+1+(n+1+1)=n+3 by omega];exact (h.cut q).cut q'
  obtain ⟨k,w⟩:=H.walk (by decide)
  obtain ⟨x,hx,S,c,f⟩:=w.empty (by decide) H
  obtain ⟨⟨d,r⟩,hd⟩:=card_pos.mp (c.symm ▸ w.positive : 0<S.card)
  obtain ⟨le,t⟩:=f _ hd
  refine ⟨x,hx,d+1+1,by omega,by omega,r,t.1,?_⟩
  exact t.gap.trans ((gap_shift (h.cut q).lip q' hx d r).trans (gap_shift h.lip q hx _ r))

theorem funded.early_high (B:funded n z) (h:Feasible 3 3 (n+7) z)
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

theorem funded.low_cross (B:funded n z) (h:Feasible 3 3 (n+7) z) (flat:¬Active (root 3 z))
    (act:Active (root 3 (child z i))) (tj:t≠j) (same:color z i t=color z i j)
    (nr:r≠0) (f:cross 1 1 r z i j.val≠0) : 3≤cross 1 1 r z i j.val := by
  obtain ⟨x,hx,g⟩:=B.early_high h act tj same (forbid_lower (a:=0) (n:=n+4) h flat nr f act)
  have w:=no_internal (a:=0) (n:=n+4) h flat nr f act hx
  have k:load 3 1 r z (put i (put j x))=cross 1 1 r z i j.val*3:=by
    rw [load_step h.lip,scale_cross h.lip flat,w]
    simp
  have a:=load_any (d:=1) (r:=(1:T)) h.free (put_lt i (put_lt j hx)) (by decide)
  have b:=load_any (d:=1) (r:=(2:T)) h.free (put_lt i (put_lt j hx)) (by decide)
  norm_num at a b
  rcases (by decide:∀r:T,r≠0→ r=1 ∨ r=2) r nr with rfl|rfl <;> omega

variable {U:ℤ} {D:ℕ}
theorem CapDown (h:Feasible 3 2 (n+6) z) (nr:D=n+3 ∨ r≠0)
    (w:gap 2 D r z (put i j.val)=0) (eq:(3:ℤ)^D∣z (put l t.val)-z (put i j.val))
    (v:cross 1 D r z i j.val≠0) :
    cross 1 D r z l t.val≤cross 1 D r z i j.val := by
  have F:load 2 D r z (put i j.val)≤3^1:=by
    rcases nr with rfl|e
    · exact top_limit h.free (by omega) (put_lt i (val_lt j)) r
    exact load_any h.free (put_lt i (val_lt j)) e
  have g:=le_gap (put_lt l (val_lt t)) eq r
  change load 2 D r z (put l t.val) ≤ load 2 D r z (put i j.val) + gap 2 D r z (put i j.val) at g
  rw [w,load_step h.lip,load_step h.lip] at g
  rw [load_step h.lip] at F
  omega

theorem law_of (H:Label z) (h:Feasible 3 2 (n+6) z) (flat:¬Active (root 3 z))
    (B:Shared z (frequent H i) D U) (hd:2≤D) (nr:D=n+3 ∨ r≠0)
    (p:forkRow (frequent H) (single H) i)
    (eq:readAt z D U i (H.B i)=readAt z D U i (H.A i))
    (w:gap 2 D r z (put i (H.A i).val)=0) :
    law (readAt z D U i (H.A i)) (readAt z D U (i+1) (H.C (i+1)))
      (readAt z D U (i-1) (H.C (i-1))) r := by
  have Eq (l:T) (e:frequent H i=single H l):
      (3:ℤ)^D∣z (put l (H.C l).val)-z (put i (H.A i).val):=by
    simpa using dvd_sub (B _ (H.C l) e.symm) (B _ (H.A i) rfl)
  have f:=CapDown (j:=H.A i) (t:=H.C (i+1)) h nr w (Eq _ p.1)
  have g:=CapDown (j:=H.A i) (t:=H.C (i-1)) h nr w (Eq _ p.2.1)
  have q:color z i (H.A i)=frequent H i:=rfl
  have x:=deep_third h.lip flat B hd q r
  rw [p.1,H.deep_single,←p.1,p.2.1,H.deep_single] at x
  have y:=deep_third h.lip flat B hd (i:=i+1) (j:=H.C (i+1)) p.1.symm r
  rw [(by decide:∀i:T,i+1+1=i-1) i,add_sub_cancel_right,H.deep_pair,eq,p.2.1,H.deep_single] at y
  have z':=deep_third h.lip flat B hd (i:=i-1) (j:=H.C (i-1)) p.2.1.symm r
  rw [sub_add_cancel,(by decide:∀i:T,i-1-1=i+1) i,H.deep_pair,eq,p.1,H.deep_single] at z'
  rw [x,y] at f
  rw [x,z'] at g
  exact fun v=>⟨f v,g v⟩

#print axioms funded.low_cross
#print axioms law_of

end Torus.Pencil.Trio.Deeper
