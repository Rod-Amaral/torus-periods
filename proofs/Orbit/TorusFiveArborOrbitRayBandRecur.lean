import TorusFiveArborOrbitRayBandOuter
namespace Torus.Cutoff
open Finset
variable {a b d m n k p q t j r l h:ℕ}


theorem must_square (hm:1<m) (P:p.Prime) (large:2*m<p)
    (lo:m*(p+1)≤h) (hi:h<2*(m*p)) (H:Clip (m*p) h r):p^2∣r:=by
  let n:=p^2*period m
  have V:0<n:=Nat.mul_pos (Nat.pow_pos P.pos) (period_pos _)
  have E:tau (m*p) n=2*(m*p):=by
    unfold n
    rw [above_square hm P large (period_pos _),tau_full_period stabilize m (by omega)]
    ring
  have D:p^2∣n:=dvd_mul_right ..
  apply (Nat.dvd_add_iff_right D).mpr
  by_contra G
  have F:=below_square hm P large (Nat.add_pos_left V r) G
  have :=H.2 _ V
  omega

theorem clip_lift (hm:1<m) (P:p.Prime) (large:2*m<p) (lo:m*(p+1)≤h):
    Clip (m*p) h (p^2*r) ↔ Clip m (h/p) r:=by
  constructor
  · intro H
    refine ⟨Nat.pos_of_mul_pos_left H.1,fun k hk=>?_⟩
    have V:=H.2 _ (Nat.mul_pos (Nat.pow_pos P.pos (n:=2)) hk)
    rw [←Nat.mul_add,above_square hm P large (by omega),above_square hm P large hk] at V
    exact (clip_scaled P.pos _ _ _).mp V
  intro H
  refine ⟨Nat.mul_pos (Nat.pow_pos P.pos) H.1,fun n hn=>?_⟩
  by_cases D:p^2∣n
  · obtain ⟨k,rfl⟩:=D
    have F:0<k:=Nat.pos_of_mul_pos_left hn
    rw [←Nat.mul_add,above_square hm P large (by omega),above_square hm P large F]
    exact (clip_scaled P.pos _ _ _).mpr (H.2 _ F)
  have L:¬p^2∣n+p^2*r:=mt (Nat.dvd_add_iff_left (dvd_mul_right ..)).mpr D
  have :=below_square hm P large (Nat.add_pos_left hn _) L
  have :=below_square hm P large hn D
  omega

theorem clip_recursive (hm:1<m) (P:p.Prime) (large:2*m<p)
    (lo:m*(p+1)≤h) (hi:h<2*(m*p)):
    Clip (m*p) h r ↔ p^2∣r ∧ Clip m (h/p) (r/p^2):=by
  constructor
  · intro H
    have D:=must_square hm P large lo hi H
    refine ⟨D,(clip_lift hm P large lo).mp ?_⟩
    rwa [Nat.mul_div_cancel' D]
  rintro ⟨D,H⟩
  have Y:=(clip_lift hm P large lo).mpr H
  rwa [Nat.mul_div_cancel' D] at Y

end Torus.Cutoff
