import TorusFiveNextBank
import TorusFiveNextOne
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


theorem neighbor_fixed (h:Feasible 3 (a+5) (2*(a+5)+1) z) (flat:¬Active (root 3 z))
    (y:Active (root 3 (child z l))) (il:i≠l) :
    Prefix 3 (a+4) 2 (child z i) := by
  obtain ⟨r,H⟩:=neighbor (a:=a+1) h flat y il
  refine H.outcome.resolve_right (fun P=>?_)
  obtain ⟨j,k,t,tk,e,L,R,b⟩:=P.pick
  have sub:=h.restrict i
  have D:=sub.restrict j
  have w:=D.restrict k
  have act:=P.act j
  have q:=no_second D.lip D.free act k
  have q':=forbid_lower (a:=a+1) (n:=2*a+7) sub H.flat (by decide: (1:T)≠0) L.ne' act
  have d:Shortfall 3 (a+1) (a+5) 5 (child (child (child z i) j) k):=by
    apply ternary_short
    rw [show a+2+(a+5+1)=2*(a+5)-2 by omega]
    exact w
  obtain ⟨x,hx,V⟩:=d
  change 5*3^(a+1)≤3*waste 3 (a+2) (a+5) (child (child (child z i) j) k) x at V
  change x<3^(a+2) at hx
  obtain ⟨s,S⟩:=D.slot act tk e
  have G:=((S x hx).branch sub).branch h
  have g:=grandBound (a:=a) h hx G.1 q q'
  have p (u:T) (nu:u≠0) (f:0<cross 1 1 u (child z i) j k.val) :
      load (a+5) 1 u z (put i (put j (put k x)))=
      cross 1 1 u z i j.val*3^(a+3)+3*(cross 1 1 u (child z i) j k.val*3^(a+2)):=by
    rw [load_step h.lip,scale_cross h.lip flat,load_step sub.lip,scale_cross sub.lip H.flat,
      no_internal (a:=a+1) (n:=2*a+7) sub H.flat nu f.ne' act hx,mul_zero,add_zero]
  dsimp only [freePart] at g
  rw [G.2.1,p 1 (by decide) L,p 2 (by decide) R] at g
  have B:=Nat.mul_le_mul_right (3^(a+2)) b
  have C:=Nat.mul_le_mul_right (3^(a+3)) (neighbor_cap (a:=a+1) h flat y il j)
  rw [add_mul] at B C
  rw [show a+1+3=a+4 by omega,pow_succ' 3 (a+4),pow_succ' 3 (a+3)] at g
  rw [pow_succ' 3 (a+2)] at C g
  rw [pow_succ' 3 (a+1)] at C g B
  have pos:=Nat.pow_pos (by decide:0<3) (n:=a+1)
  omega

#print axioms neighbor_fixed

end Torus.Pencil.Trio
