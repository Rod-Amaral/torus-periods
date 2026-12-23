import TorusFiveArborChainExtra
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

namespace Peaks
open scoped Classical
variable {w v:ℕ→ℤ} {m l₀:ℕ} {g:ℕ→ℕ}

def Weak (p a d:ℕ) [Fact p.Prime] (z:ℕ→ℤ):Prop:=
  ∃s:ZMod p,s≠0 ∧ Thin p a d s z

/-- Cut D extra output digits after fixing k input digits.
    Keep the charge information at all later levels. -/
structure Reduction (p a n D k:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (m:ℕ) (w:ℕ→ℤ) : Prop where
  room:k≤a
  cost:m+(D+k)=n
  graph:Feasible p (a-k+1) m w
  later:∀d,Weak p a (D+d) z → Weak p (a-k) d w
  data:∃u<p^k,∀x<p^(a-k+1),∀y<p^(a-k+1),
     z (u+p^k*y)-z (u+p^k*x)=(p:ℤ)^(D+k)*(w y-w x)

theorem mute (safe:2<p ∨ D≤n) (H:Feasible p (a+1) n z) (S:Silent p a D z):
    ∃m w,Reduction p a n D 0 z m w:=by
  induction D generalizing z n with
  | zero=>exact ⟨n,z,le_rfl.trans (Nat.zero_le a),rfl,H,fun d=>by simp,
      ⟨0,by simp,by simp⟩⟩
  | succ D ih=>
    have Q:Quiet p (a+1) z:=fun x hx r R=>S x hx 0 (Nat.succ_pos _) r (mem_units.mp R)
    have K:0<n:=by
      rcases safe with h|h
      · exact Nat.lt_of_le_of_lt (Nat.zero_le _) (H.high_odd h)
      omega
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    have T:Silent p a D (Torus.Tree.cut p (a+1) z):=by
      intro x hx d hd r R
      rw [←shift_load H.lip Q d r hx]
      exact S x hx _ (by omega) r R
    obtain ⟨m,w,B⟩:=ih (by omega) (H.cut Q) T
    refine ⟨m,w,Nat.zero_le _,by have:=B.cost;omega,B.graph,?_,?_⟩
    · rintro d ⟨r,R,L⟩
      apply B.later
      rw [show D.succ+d=D+d+1 by omega] at L
      exact ⟨r,R,L.shift H.lip Q⟩
    obtain ⟨u,hu,U⟩:=B.data
    simp only [pow_zero,Nat.lt_one_iff] at hu
    subst u
    refine ⟨0,by simp,?_⟩
    simp only [pow_zero,one_mul,zero_add] at U ⊢
    intro x hx y hy
    rw [cut_diff H.lip Q hx hy,U _ hx _ hy,Nat.add_zero,Nat.add_zero,pow_succ',mul_assoc]

theorem reduce (safe:2<p ∨ D+k≤n) (H:Feasible p (a+1) n z) (P:Pocket p D k a z):
    ∃m w,Reduction p a n D k z m w:=by
  induction P generalizing n with
  | found S=>exact mute safe H S
  | @step k a z i S ih=>
    have K:0<n:=by
      rcases safe with h|h
      · exact Nat.lt_of_le_of_lt (Nat.zero_le _) (H.high_odd h)
      omega
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    obtain ⟨m,w,U⟩:=ih (by omega) (H.restrict i)
    refine ⟨m,w,by have:=U.room;omega,by have:=U.cost;omega,?_,?_,?_⟩
    · rw [Nat.succ_sub_succ_eq_sub];exact U.graph
    · rintro d ⟨s,N,L⟩
      rw [Nat.succ_sub_succ_eq_sub]
      exact U.later d ⟨s,N,L.branch H.lip i⟩
    obtain ⟨u,hu,G⟩:=U.data
    rw [Nat.succ_sub_succ_eq_sub]
    refine ⟨put i u,put_lt i hu,?_⟩
    intro x hx y hy
    have X (v:ℕ):put i u+p^(k+1)*v=put i (u+p^k*v):=by
      unfold put;rw [pow_succ'];ring
    rw [X,X,dy H.lip,G x hx y hy,Nat.add_succ,pow_succ',mul_assoc]

#print axioms reduce

end Peaks

end Depth

end Torus.Pencil.Arbor
