import TorusFiveDuplexGaps
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


def Demand (a n:ℕ) (z:ℕ→ℤ) := ∀x<3^(a+3),∀d:ℕ,2≤d→d≤n+3→∀s:T,d=n+3 ∨ s≠0→∀r:T,r≠0→
    5*3^(a+2)+3*gap (a+3) d s z x + (if d=2 then 0 else 3*gap (a+3) 2 r z x) ≤ 3*early (a+3) z x

theorem Demand.move (u:Demand (a+1) n z) (hz:Lip 3 z)
    (B:Prefix 3 (a+4) 2 z) (i:T) : Demand a n (child z i) := by
  intro x hx d hd le s ns r nr
  have g:=u _ (put_lt i hx) d hd le s ns r nr
  rw [show a+1+3=a+4 from rfl,steps hz B i hx,pow_succ' 3 (a+2)] at g
  have l:=gap_branch hz i (a+3) d x s
  have k:=gap_branch hz i (a+3) 2 x r
  rw [show a+3+1=a+4 from rfl] at l k
  split_ifs at g ⊢ <;> omega

theorem Demand.flat (u:Demand 0 n z) (h:Feasible 3 3 (n+7) z) (p:Both 1 z)
    (flat:¬Active (root 3 z)) (i:T) : ¬Active (root 3 (child z i)) := by
  intro act
  have sub:=h.restrict i
  obtain ⟨j,t,tj,e⟩:=sub.duplicate (by decide)
  have q:=no_second sub.lip sub.free act j
  have q':=quiet_level (sub.restrict j) q (by decide:(1:T)≠0) (by
    intro x hx
    have g:=(p 1 (by decide)).move h.lip i _ (put_lt j hx)
    norm_num at g ⊢
    rw [load_step sub.lip] at g
    omega)
  obtain ⟨x,hx,d,hd,le,r,nr,g⟩:=late_one (sub.restrict j) q q'
  have P:=put_lt i (put_lt j hx)
  obtain ⟨v,V⟩:=sub.slot act tj e
  have G:=(V x hx).branch h
  have w:=u _ P d hd le r (.inr nr) 1 (by decide)
  have L:=((Nat.mul_le_mul_left 3 (gap_branch sub.lip j 1 d x r)).trans
    (gap_branch h.lip i 2 d (put j x) r))
  have a:=load_any (d:=0) (r:=(1:T)) h.free P (by decide)
  have b:=load_any (d:=0) (r:=(2:T)) h.free P (by decide)
  have E:=G.2.1
  have m (s:T) (ns:s≠0):load 3 1 s z (put i (put j x))≤6:=by
    have c:=p s ns _ P
    rw [load_step h.lip,scale_cross h.lip flat] at c ⊢
    norm_num at c ⊢
    omega
  have A:=m 1 (by decide)
  have B:=m 2 (by decide)
  norm_num [early] at w a b L E
  rcases (by decide:∀r:T,r≠0→ r=1 ∨ r=2) v G.1 with rfl|rfl <;> omega

structure Grid (n:ℕ) (z:ℕ→ℤ) : Prop where
  ok:Feasible 3 3 (n+7) z
  pre:Prefix 3 3 2 z
  act:∀i j:T,Active (root 3 (child (child z i) j))
  price:Demand 0 n z
  both:Both 1 z

#print axioms Demand.flat

end Torus.Pencil.Trio.Deeper
