import TorusFiveArborOrbitRayBandClip
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}


theorem EdgeData.last_exact (E:EdgeData q p a b):
    IsLeast {r|Cutoff.Period (2*q*p) (last q p b) r} (ceiling q p a b) ∧
    ∀r,Cutoff.Period (2*q*p) (last q p b) r ↔ 0<r ∧ ceiling q p a b∣r:=
  (E.critical (E.below.trans_le E.starts) le_rfl).2

theorem EdgeData.clip_low (E:EdgeData q p a b) (D:d<last q p b):
    IsLeast {r|Cutoff.Clip (2*q*p) d r} (ceiling q p a b) ∧
    ∀r,Cutoff.Clip (2*q*p) d r ↔ 0<r ∧ ceiling q p a b∣r:=
  (Cutoff.Clip.of_full E.size E.upper _).comparison D E.last_exact.2

theorem clip_mid_start (Q:q.Prime) (big:17≤q) (P:p.Prime) (large:12*q+4≤p)
    (high:2*(p+1)≤q^(b+1)) (D:last q p b≤d):
    Cutoff.Clip (2*q*p) d (p^2*upperLevel q p b):=by
  have :=P.pos
  exact (Cutoff.clip_iff (by unfold upperLevel;positivity)).mpr
    (fun _ V=>upper_steady Q big P large high (D.trans_lt V))

theorem EdgeData.clip_mid (E:EdgeData q p a b) (D:last q p b≤d) (U:d<2*q*(p+1)):
    IsLeast {r|Cutoff.Clip (2*q*p) d r} (p^2*upperLevel q p b) ∧
    ∀r,Cutoff.Clip (2*q*p) d r ↔ 0<r ∧ p^2*upperLevel q p b∣r:=
  (clip_mid_start E.qprime E.big E.prime E.large E.high D).comparison U E.upper_exact.2

theorem EdgeData.first_gap (E:EdgeData q p a b):p^2*upperLevel q p b<ceiling q p a b:=by
  have P:=E.prime
  have Q:=E.qprime
  have V:=(Nat.clog_le_iff_le_pow Nat.prime_two.one_lt).mpr E.base
  have U:=Nat.pow_lt_pow_right (by decide:1<2) (show Nat.clog 2 (p+1)<a+1 by omega)
  exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right U (Nat.pow_pos Q.pos))
    (Nat.pow_pos P.pos)

theorem EdgeData.full_visible (E:EdgeData q p a b):
    IsLeast {r|Cutoff.Clip (2*q*p) d r} (ceiling q p a b) ↔ d<last q p b:=by
  refine ⟨fun H=>?_,fun D=>(E.clip_low D).1⟩
  by_contra! L
  exact E.first_gap.not_ge (H.2 (clip_mid_start E.qprime E.big E.prime E.large E.high L))


end Torus.Duplex.Ridge.Palette
