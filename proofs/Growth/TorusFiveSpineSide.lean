import TorusFiveSpineSave
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


theorem Save.exclude (u:Save (a+2) b z) (h:Feasible 3 (a+4) (n+3) z)
    (flat:¬Active (root 3 z)) (hb:2≤b) (eq:n+3=a+4+(b+1)) (P:Side z) : False := by
  obtain ⟨j,k,t,tk,e,L,R,w⟩:=P.pick
  have D:=h.restrict j
  have C:=D.restrict k
  have act:=P.act j
  have q:=no_second D.lip D.free act k
  have q':=forbid_lower (a:=a+1) h flat (by decide:(1:T)≠0) L.ne' act
  have d:Shortfall 3 (a+1) b (5) (child (child z j) k):=by
    apply ternary_short
    rw [show a+2+(b+1)=n+1 by omega]
    exact C
  obtain ⟨x,hx,V⟩:=d
  change 5*3^(a+1)≤3*waste 3 (a+2) b (child (child z j) k) x at V
  change x<3^(a+2) at hx
  rw [←delayed_quiet C.lip q q' hx hb] at V
  have Q:=delayed_branch D.lip k (a+2) b x
  have F:=delayed_branch h.lip j (a+3) b (put k x)
  rw [show a+2+1=a+3 from rfl] at Q
  rw [show a+3+1=a+4 from rfl] at F
  obtain ⟨s,S⟩:=D.slot act tk e
  have G:=(S x hx).branch h
  have m (r:T) (nr:r≠0) (f:0<cross 1 1 r z j k.val) :
      load (a+4) 1 r z (put j (put k x))=cross 1 1 r z j k.val*3^(a+2):=by
    rw [load_step h.lip,scale_cross h.lip flat,no_internal (a:=a+1) h flat nr f.ne' act hx,
      mul_zero,add_zero]
  have g:=u _ (put_lt j (put_lt k hx))
  rw [show a+2+2=a+4 from rfl,early,m 1 (by decide) L,m 2 (by decide) R] at g
  have U:=Nat.mul_le_mul_right (3^(a+2)) w
  rw [add_mul] at U
  have B:=G.2.1
  have A:=load_any (d:=0) (r:=(1:T)) h.free (put_lt j (put_lt k hx)) (by decide)
  have E:=load_any (d:=0) (r:=(2:T)) h.free (put_lt j (put_lt k hx)) (by decide)
  rw [pow_succ' 3 (a+2)] at A E
  rw [pow_succ' 3 (a+1)] at A E U g
  change load (a+4) 0 s z (put j (put k x))=0 at B
  rw [show a+3+1=a+4 from rfl] at A E
  have pos:=Nat.pow_pos (by decide:0<3) (n:=a+1)
  rcases (by decide:∀r:T,r≠0→ r=1 ∨ r=2) s G.1 with rfl|rfl <;> omega

#print axioms Save.exclude

end Torus.Pencil.Trio.Deeper
