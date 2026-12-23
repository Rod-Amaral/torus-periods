import TorusFiveArborFibreStrict
namespace Torus.Pencil.Arbor.Depth.Fibre
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a d b x y k n t u m j q r e v w : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l h ρ σ : ZMod p}
variable {U V:Finset ℕ}
local notation "F" => ZMod p
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

omit [Fact p.Prime] in
theorem in_range (X:x<p^m) (U:u<p^a):x+p^m*u<p^(m+a):=by
  have K:=Nat.mul_le_mul_left (p^m) (show u+1≤p^a from U)
  rw [Nat.mul_add,Nat.mul_one] at K
  rw [pow_add]
  omega

theorem zoom (H:Feasible p (m+a) (m+n) z) (X:x<p^m):
    ∃w:ℕ→ℤ,Feasible p a n w ∧ ∀u v:ℕ,
      z (x+p^m*v)-z (x+p^m*u)=(p:ℤ)^m*(w v-w u):=by
  induction m generalizing z x with
  | zero=>
    rw [zero_add,zero_add] at H
    rw [pow_zero] at X
    exact ⟨z,H,by simp [show x=0 by omega]⟩
  | succ m ih=>
    rw [Nat.succ_add,Nat.succ_add] at H
    obtain ⟨i,x,X₁,rfl⟩:=breakdown X
    obtain ⟨w,W,E⟩:=ih (H.restrict i) X₁
    refine ⟨w,W,?_⟩
    have B (v:ℕ):put i x+p^(m+1)*v=put i (x+p^m*v):=by
      unfold put;rw [pow_succ'];ring
    intro u v
    rw [B,B,dy H.lip,E,pow_succ',mul_assoc]

theorem scale (m a d:ℕ) (ρ:F) (X Z:ℤ):
    wt (m+a) d ρ ((p:ℤ)^m*X) ((p:ℤ)^m*Z)=p^m*wt a d ρ X Z:=by
  induction m with
  | zero=>simp
  | succ m ih=>
    rw [Nat.succ_add,pow_succ',pow_succ' p,mul_assoc,mul_assoc (p:ℤ) _ Z,wt_step,ih,
      Nat.mul_assoc]

omit [Fact p.Prime] in
theorem offset (p x m u v:ℕ):((x+p^m*v:ℕ):ℤ)-(x+p^m*u:ℕ)=(p:ℤ)^m*((v:ℤ)-u):=by
  push_cast
  ring

end Torus.Pencil.Arbor.Depth.Fibre
