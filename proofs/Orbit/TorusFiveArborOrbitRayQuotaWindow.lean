import TorusFiveArborOrbitRayQuotaUpper
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}

variable {b₀ b₁ u₀ v₀ w₀ h₀ t₀ x₀ y₀ z₀ k₀ D A K:ℕ} {S:Finset ℕ}


def buffer (r:ℕ):=8192*r*r*(r+1)

theorem buffer_bounds (R:2≤r) (P:q.Prime) (K:12*r*q+4*r<k)
    (J:0<d) (H:q^(k+1)+d=r*(p+1))
    (I:buffer r*q^A*d≤q^(k+1)):
    4096*r+2048≤p ∧ 12*q+4≤p ∧ 2*(r*q^A)<p ∧
    64*r*(r*(q^A*(r+1))*d)≤q^(k+1):=by
  let y:=r+1
  let B:=8192*r*r*y
  have E:B*q^A*d≤q^(k+1):=I
  have D:q^(k+1)<r*(p+1):=by omega
  have :=show 0<y by unfold y;omega
  have B₁:=Nat.le_mul_of_pos_right (q^A) J
  have V:8192*r*(q^A) < p+1:=by
    apply Nat.lt_of_mul_lt_mul_left (a:=r)
    have T:B*q^A*d<r*(p+1):=E.trans_lt D
    unfold B at T
    have B₄:=Nat.le_mul_of_pos_right (q^A*d) (show 0<y by omega)
    nlinarith only [T,Nat.mul_le_mul_left (8192*r*r) (B₁.trans B₄)]
  have M:12*q+4<p+1:=by
    apply Nat.lt_of_mul_lt_mul_left (a:=r)
    have T:=Nat.lt_pow_self (n:=k+1) P.one_lt
    rw [mul_assoc 12] at K
    rw [mul_add,mul_left_comm r 12,mul_comm r 4]
    omega
  have T:=Nat.le_mul_of_pos_right (8192*r) (Nat.pow_pos P.pos (n:=A))
  refine ⟨by omega,by omega,?_,?_⟩
  · rw [mul_assoc 8192] at V
    have :=Nat.le_mul_of_pos_right r (Nat.pow_pos P.pos (n:=A))
    omega
  have L:64*r*(r*(q^A*y)*d)≤B*q^A*d:=by
    unfold B
    nlinarith only [Nat.zero_le (r*r*q^A*y*d)]
  exact L.trans E

theorem matched_reserve (M:2≤m) (H:h.Prime) (B:0<b) (Z:m<h)
    (R:r=m*h^b) (J:TailRoom m (h^b)) (Q:q.Prime)
    (K:12*r*q+4*r<k) (U:aligned r (4*(4*r*r)) (q^(k+1)))
    (P:p.Prime) (I:0<d) (E:q^(k+1)+d=r*(p+1))
    (W:buffer r*q^A*d≤q^(k+1)):
    129*(d+8*r)+257≤p ∧ 12*q+4≤p ∧ 2*(r*q^A)<p ∧
    Reserve r p d (p+1+q^A*d):=by
  have L:2≤r:=by rw [R];exact M.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos H.pos))
  obtain ⟨V,Y,D,F⟩:=buffer_bounds L Q K I E W
  have T:3≤q^A*(r+1):=(show 3≤r+1 by omega).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos Q.pos))
  have G:=(scale_wide L T V E F).2
  exact ⟨G,Y,D,tail_reserve M H B Z R P J G (scale_pair L (Nat.pow_pos Q.pos) E F U) (by omega)⟩

end Torus.High
