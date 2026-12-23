import TorusFiveShadeNear
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


def Leftover (a b:ℕ) (z:ℕ→ℤ) := ∀x<3^(a+4),
  3^(a+3)+postponed (a+4) b z x≤early (a+4) z x

theorem Leftover.move (u:Leftover (a+1) b z) (hz:Lip 3 z)
    (B:Prefix 3 (a+5) 2 z) (i:T) : Leftover a b (child z i) := by
  intro x hx
  have g:=u _ (put_lt i hx)
  rw [show a+1+4=a+5 from rfl,show a+1+3=a+4 from rfl,steps hz B i hx,pow_succ'] at g
  have f:=delayed_branch hz i (a+4) b x
  rw [show a+4+1=a+5 from rfl] at f
  omega

structure Block (a b:ℕ) (z:ℕ→ℤ) : Prop where
  ok:Feasible 3 (a+4) (b+5+a) z
  hb:2≤b
  flat:¬Active (root 3 z)
  live:∀i:T,¬Quiet 3 (a+3) (child z i)
  price:Leftover a b z

variable (P:Block a b z)
include P

theorem Block.need {k:ZMod 3} (act:Active (root 3 (child z j)))
    (tk:t≠k) (e:color z j t=color z j k)
    (q':Quiet 3 (a+2) (Torus.Tree.cut 3 (a+2) (child (child z j) k))) :
    ∃ x<3^(a+2),5*3^(a+2)≤load (a+4) 1 (1:T) z (put j (put k x))+
      load (a+4) 1 (2:T) z (put j (put k x)) := by
  have h:Feasible 3 (a+4) (a+b+2+3) z:=by rw [show a+b+2+3=b+5+a by omega];exact P.ok
  have D:=h.restrict j
  have C:=D.restrict k
  have q:=no_second D.lip D.free act k
  have d:Shortfall 3 (a+1) b (5) (child (child z j) k):=by
    apply ternary_short
    rw [show a+2+(b+1)=a+b+2+1 by omega]
    exact C
  obtain ⟨x,hx,V⟩:=d
  change 5*3^(a+1)≤3*waste 3 (a+2) b (child (child z j) k) x at V
  change x<3^(a+2) at hx
  rw [←delayed_quiet C.lip q q' hx P.hb] at V
  have Q:=delayed_branch D.lip k (a+2) b x
  have F:=delayed_branch h.lip j (a+3) b (put k x)
  rw [show a+2+1=a+3 from rfl] at Q
  rw [show a+3+1=a+4 from rfl] at F
  obtain ⟨s,S⟩:=D.slot act tk e
  have G:=(S x hx).branch h

  have g:=P.price _ (put_lt j (put_lt k hx))
  rw [early] at g
  refine ⟨x,hx,?_⟩
  have B:=G.2.1
  have A:=load_any (d:=0) (r:=(1:T)) h.free (put_lt j (put_lt k hx)) (by decide)
  have E:=load_any (d:=0) (r:=(2:T)) h.free (put_lt j (put_lt k hx)) (by decide)
  rw [pow_succ' 3 (a+2)] at A E g
  rw [pow_succ' 3 (a+1)] at A E g ⊢
  change load (a+4) 0 s z (put j (put k x))=0 at B
  rw [show a+3+1=a+4 from rfl] at A E
  rcases (by decide:∀r:T,r≠0→ r=1 ∨ r=2) s G.1 with rfl|rfl <;> omega


#print axioms Block.need

end Torus.Pencil.Trio.Deeper
