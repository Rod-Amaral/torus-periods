import TorusFiveArborReachBase
import TorusFiveVoteDepth
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

def Thin (p a d:ℕ) [Fact p.Prime] (s:ZMod p) (z:ℕ→ℤ):Prop:=
  ∀x<p^(a+1),2*load (a+1) d s z x<p^a

theorem Thin.branch (L:Thin p (a+1) d s z) (H:Lip p z) (i:F):
    Thin p a d s (child z i):=by
  intro x hx
  have B:=L _ (put_lt i hx)
  rw [load_step H,pow_succ'] at B
  apply Nat.lt_of_mul_lt_mul_left (a:=p)
  rw [mul_left_comm]
  omega

theorem Thin.shift (L:Thin p a (d+1) s z) (H:Lip p z) (Q:Quiet p (a+1) z):
    Thin p a d s (Torus.Tree.cut p (a+1) z):=by
  intro x hx
  rw [←shift_load H Q d s hx]
  exact L x hx

theorem removeChain (H:Feasible p (a+1) (n+k) z) (L:Thin p a (d+k) s z)
    (chain:∀j<k,Room p a j z):
    ∃w,Feasible p (a+1) n w ∧ Thin p a d s w:=by
  induction k generalizing z with
  | zero=>exact ⟨z,H,L⟩
  | succ k ih=>
    obtain ⟨r,N,G⟩:=chain 0 (Nat.succ_pos k)
    have Q:=spare H.lip (limited H.free) N G
    apply ih (H.cut Q) (L.shift H.lip Q)
    intro j hj
    obtain ⟨u,U,T⟩:=chain (j+1) (by omega)
    exact ⟨u,U,fun x hx=>by rw [←shift_load H.lip Q _ _ hx];exact T x hx⟩

theorem removeBoth (H:Feasible p (a+1) (n+(k+1)+t) z)
    (L:Thin p a (d+(k+1)+t) s z) (P:Prefix p (a+1) t z)
    (N:r≠0) (zero:∀x<p^(a+1),load (a+1) t r z x=0)
    (chain:∀j<k,Room p a (t+1+j) z):
    ∃w,Feasible p (a+1) n w ∧ Thin p a d s w:=by
  induction t generalizing z with
  | zero=>
    apply removeChain (k:=k+1) (n:=n) (d:=d) H L
    rintro (_|j) hj
    · exact ⟨r,N,fun x hx=>by rw [zero x hx];exact Nat.pow_pos (prime p).pos⟩
    simpa [add_comm 1] using chain j (by omega)
  | succ t ih=>
    have Q:=prefix_quiet H.lip P zero
    apply ih (H.cut Q) (L.shift H.lip Q)
    · intro x hx y hy
      have E:=P x hx y hy
      rw [pow_succ',cut_diff H.lip Q hx hy] at E
      exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)).mp E
    · intro x hx
      rw [←shift_load H.lip Q t r hx]
      exact zero x hx
    intro j hj
    obtain ⟨c,C,T⟩:=chain j hj
    exact ⟨c,C,fun x hx=>by rw [←shift_load H.lip Q _ _ hx,show t+1+j+1=t.succ+1+j by omega];exact T x hx⟩

#print axioms removeBoth

end Depth

end Torus.Pencil.Arbor
