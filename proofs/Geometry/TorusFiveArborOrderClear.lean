import TorusFiveArborOrderBound
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

namespace Orders
variable {q J K M L:ℕ} {w:ℕ→ℤ} {g:ℕ→ℕ}

theorem LocalBound.clear (B:LocalBound p a a d z u):Clear p a d a z u:=by
  intro y hy b hb E T
  obtain ⟨s,N,V⟩:=slopeExists E T
  have K:=B s N
  rw [max_eq_left (Nat.sub_le _ _)] at K
  have Y:wt a d s ((y:ℤ)-u) (z y-z u)≤exterior (a+1) d a s z u:=
    single_le_sum (f:=fun y:ℕ=>wt a d s ((y:ℤ)-u) (z y-z u))
      (fun _ _=>Nat.zero_le _) (mem_range.mpr hy)
  rw [wt_exact s d hb E,ite_eq_left V] at Y
  have:=Nat.pow_pos (prime p).pos (n:=b)
  omega

theorem Node.final (odd:2<p) (H:Feasible p (a+1) n z) (P:Node p (a+1) a d z u):
    (∀x<p,∀y<p,(p:ℤ)^(a+d) ∣ z (u+p^a*y)-z (u+p^a*x)) ∧
      Clear p a d a z u ∧
      ∀s:ZMod p,s≠0 → ∃x<p,slice (a+1) d a s z (u+p^a*x)=p^a:=by
  obtain ⟨B,R⟩:=P.bounds odd H
  obtain ⟨_,hv,G,_⟩:=P
  rw [show a+1-a=1 by omega,pow_one] at G R
  refine ⟨G,B.clear,?_⟩
  intro s N
  obtain ⟨x,hx,L⟩:=R s N
  rw [max_eq_left (Nat.sub_le _ _)] at L
  have lt:u+p^a*x<p^(a+1):=by
    rw [pow_succ,add_comm]
    exact lt_of_lt_of_le (Nat.add_lt_add_left hv _) (by
      rw [←Nat.mul_succ]
      exact Nat.mul_le_mul_left _ hx)
  exact ⟨x,hx,le_antisymm (slice_le.trans (load_any H.free lt N)) (by omega)⟩

theorem finalGroup (odd:2<p) (H:Feasible p (a+1) n z) (P:Peak p (a+1) a d z):
    ∃v<p^a,(∀x<p,∀y<p,(p:ℤ)^(a+d) ∣ z (v+p^a*y)-z (v+p^a*x)) ∧
      Clear p a d a z v ∧
      ∀s:ZMod p,s≠0 → ∃x<p,slice (a+1) d a s z (v+p^a*x)=p^a:=by
  obtain ⟨le,u,hu,G,T⟩:=P
  exact ⟨u,hu,Node.final (u:=u) odd H ⟨le,hu,G,T⟩⟩

theorem last729 (H:Feasible 3 6 14 z):
    ∃d<8,∃v<243,(∀x<3,∀y<3,(3:ℤ)^(5+d) ∣ z (v+243*y)-z (v+243*x)) ∧
      Clear 3 5 d 5 z v ∧
      ∀s:ZMod 3,s≠0 → ∃x<3,slice 6 d 5 s z (v+243*x)=243:=by
  obtain ⟨g,G⟩:=(width729 H).1
  have U:=G.bound 5 (by decide)
  exact ⟨g 5,by omega,finalGroup (a:=5) (by decide) H (G.peak _ (by decide:5<6))⟩

#print axioms finalGroup
#print axioms last729

end Orders

end Depth

end Torus.Pencil.Arbor
