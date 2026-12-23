import TorusFiveArborLevelFive
import TorusFiveRisePoll
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

variable {M₀ N₀:ℕ} {Z₀:ℕ→ℤ}

theorem Trace.chain (top:Feasible p M₀ N₀ Z₀) (J:Below p M₀ N₀ Z₀ (a+1) (n+k) z) (L:Thin p a (d+k) s z)
    (chain:∀j<k,Room p a j z):
    ∃w,Below p M₀ N₀ Z₀ (a+1) n w ∧ Thin p a d s w:=by
  induction k generalizing z with
  | zero=>exact ⟨z,J,L⟩
  | succ k ih=>
    have H:=J.valid top
    obtain ⟨r,N,G⟩:=chain 0 (Nat.succ_pos k)
    have Q:=spare H.lip (limited H.free) N G
    apply ih (J.lower Q) (L.shift H.lip Q)
    intro j hj
    obtain ⟨u,U,T⟩:=chain (j+1) (by omega)
    exact ⟨u,U,fun x hx=>by rw [←shift_load H.lip Q _ _ hx];exact T x hx⟩

theorem Trace.both (top:Feasible p M₀ N₀ Z₀) (J:Below p M₀ N₀ Z₀ (a+1) (n+(k+1)+t) z)
    (L:Thin p a (d+(k+1)+t) s z) (P:Prefix p (a+1) t z)
    (N:r≠0) (zero:∀x<p^(a+1),load (a+1) t r z x=0)
    (chain:∀j<k,Room p a (t+1+j) z):
    ∃w,Below p M₀ N₀ Z₀ (a+1) n w ∧ Thin p a d s w:=by
  induction t generalizing z with
  | zero=>
    apply Trace.chain (k:=k+1) (n:=n) (d:=d) top J L
    rintro (_|j) hj
    · exact ⟨r,N,fun x hx=>by rw [zero x hx];exact Nat.pow_pos (prime p).pos⟩
    simpa [add_comm 1] using chain j (by omega)
  | succ t ih=>
    have H:=J.valid top
    have Q:=prefix_quiet H.lip P zero
    apply ih (J.lower Q) (L.shift H.lip Q)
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

theorem Trace.prune (top:Feasible p M₀ N₀ Z₀) (J:Below p M₀ N₀ Z₀ (a+k+1) (n+k) z) (L:Thin p (a+k) d s z):
    ∃w,Below p M₀ N₀ Z₀ (a+1) n w ∧ Thin p a d s w:=by
  induction k generalizing z with
  | zero=>exact ⟨z,J,L⟩
  | succ k ih=>exact ih (J.branch 0) (L.branch (J.valid top).lip 0)

#print axioms Trace.both
#print axioms Trace.prune

end Depth

end Torus.Pencil.Arbor
