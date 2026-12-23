import TorusFiveArborFibreChain
namespace Torus.Pencil.Arbor.Depth.Fibre
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a d b x y k n t u m j q r e v w : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l h ρ σ : ZMod p}
variable {U V:Finset ℕ}
local notation "F" => ZMod p
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {g:ℕ→ℤ} {D:ℕ}

theorem terminal_room (H:Feasible p 1 n g) (P:Prefix p 1 d g)
    (Q:Room p 0 d g):Prefix p 1 (d+1) g:=by
  obtain ⟨f,T⟩:=P.tint
  obtain ⟨r,R,V⟩:=Q
  intro u U v Y
  apply (T.diff U Y).mp
  by_contra D
  have B:First p 0 f:=by
    intro i x X
    rw [pow_zero] at X
    rw [show x=0 by omega]
  obtain ⟨i,J⟩:=Orders.fullHead H T ⟨u,U,v,Y,D⟩ B R
  have K:=V _ (put_lt i (by simp:0<p^0))
  rw [load_step H.lip] at K
  omega

theorem extra (H:Feasible p (m+1) n z) (X:x<p^m)
    (P:Flat p m 1 d z x) (C:Contact p m 1 d z x):Flat p m 1 (d+1) z x:=by
  have H':=H.raise_height (Nat.le_add_left n m)
  obtain ⟨g,G,E⟩:=zoom H' X
  have L (v:ℕ) (V:v<p^1):(p:ℤ)^d∣g v-g 0:=by
    have B:=E 0 v
    rw [mul_zero,add_zero] at B
    have T:=P v V
    rw [B,pow_add] at T
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero))).mp T
  have J:Prefix p 1 d g:=by
    intro u U v V
    simpa only [sub_sub_sub_cancel_right] using dvd_sub (L v V) (L u U)
  have K:=terminal_room G J (room H.free E X P C)
  intro v V
  have B:=E 0 v
  rw [mul_zero,add_zero] at B
  rw [B,pow_add]
  exact mul_dvd_mul_left _ (K 0 (Nat.pow_pos (prime p).pos) _ V)

end Torus.Pencil.Arbor.Depth.Fibre
