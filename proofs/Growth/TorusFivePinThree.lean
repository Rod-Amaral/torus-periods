import TorusFivePinLocal
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


theorem Weak.no_small (u:Weak 0 n z) (h:Feasible 3 2 (n+6) z) (ns:s≠0) (p:Pin 0 z s)
    (live:∀i:T,¬Quiet 3 1 (child z i)) : False := by
  have v:=u.flat h ns p
  have act (i:T):Active (root 3 (child z i)):=Classical.byContradiction fun w=>
    live i (all_quiet (Lip.sub h.lip i) w (fun _=>zero_quiet 3 _))
  have m:Margin 0 (n+4) z s:=⟨h,v,live,ns,by
    intro x hx
    have g:=p x hx
    norm_num at g ⊢
    omega⟩
  have a:=m.outcome.resolve_left (fun H=> (lower_prefix h.lip H 0).flat (act 0))
  have b:Tight n z 0:=by
    intro x hx d hd le r nr
    have g:=u x hx d hd le r nr
    norm_num [early] at g
    omega
  obtain ⟨H⟩:=label_exists h act
  obtain ⟨t,mt⟩:=a.avoid
  have c:=(b.shape H h v act).1 t
  rw [←H.size_color] at c
  simp [mt] at c

theorem Weak.one_more (u:Weak 1 n z) (h:Feasible 3 3 (n+7) z) (ns:s≠0) (p:Pin 1 z s)
    (flat:¬Active (root 3 z)) (i:T) : ¬Active (root 3 (child z i)) := by
  intro act
  have sub:=h.restrict i
  obtain ⟨j,t,tj,e⟩:=sub.duplicate (by decide)
  have q:=no_second sub.lip sub.free act j
  have q':=quiet_level (sub.restrict j) q ns (by
    intro x hx
    have g:=p.move h.lip i _ (put_lt j hx)
    norm_num at g ⊢
    rw [load_step sub.lip] at g
    omega)
  obtain ⟨x,hx,d,hd,le,r,nr,g⟩:=late_one (sub.restrict j) q q'
  have P:=put_lt i (put_lt j hx)
  obtain ⟨v,V⟩:=sub.slot act tj e
  have G:=(V x hx).branch h
  have w:=u _ P d hd le r (.inr nr)
  have L:=((Nat.mul_le_mul_left 3 (gap_branch sub.lip j 1 d x r)).trans
    (gap_branch h.lip i 2 d (put j x) r))
  have a:=load_any (d:=0) (r:=(1:T)) h.free P (by decide)
  have b:=load_any (d:=0) (r:=(2:T)) h.free P (by decide)
  have A:=load_any (d:=1) (r:=(1:T)) h.free P (by decide)
  have B:=load_any (d:=1) (r:=(2:T)) h.free P (by decide)
  have E:=G.2.1
  have c:=p _ P
  norm_num [early] at w a b A B L E c
  rw [load_step h.lip,scale_cross h.lip flat] at c
  have m:load 3 1 s z (put i (put j x))≤6:=by
    rw [load_step h.lip,scale_cross h.lip flat]
    norm_num at c ⊢
    omega
  rcases (by decide:∀r:T,r≠0→ r=1 ∨ r=2) v G.1 with rfl|rfl <;>
    rcases (by decide:∀r:T,r≠0→ r=1 ∨ r=2) s ns with rfl|rfl <;> omega
#print axioms Weak.no_small
#print axioms Weak.one_more

end Torus.Pencil.Trio.Deeper
