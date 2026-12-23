import TorusFiveArborOrbitRayBandPairsClip
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}


noncomputable def clipped (q p a b h:ℕ):ℕ:=
  if h<last q p b then ceiling q p a b
  else if h<2*q*(p+1) then p^2*upperLevel q p b
  else if h<2*(q+1)*p then p^2*(2^(Nat.clog 2 (q+1))*q^2)
  else if h<4*q*p then p^2*(q^2*2)
  else 1

theorem EdgeData.positive_clip (E:EdgeData q p a b) (h:ℕ):0<clipped q p a b h:=by
  have :=E.prime.pos
  have :=E.qprime.pos
  unfold clipped ceiling upperLevel
  split_ifs<;>positivity

theorem EdgeData.clipped_iff (E:EdgeData q p a b):
    Cutoff.Clip (2*q*p) d r ↔ 0<r ∧ clipped q p a b d∣r:=by
  have Q:=E.qprime
  have P:=E.prime
  have :=E.big
  have :=E.large
  have L:2*(q+1)*p<4*q*p:=Nat.mul_lt_mul_of_pos_right (by omega) P.pos
  unfold clipped
  split
  · exact (E.clip_low (by omega)).2 r
  split
  · exact (E.clip_mid (by omega) (by omega)).2 r
  split
  · exact Cutoff.upper_clip_factor (by omega) P (by omega) (by omega)
      (by rw [show 2*(2*q*p)=4*q*p by ring];omega)
      (fun _=>Cutoff.clip_pair_low Q E.big ((Nat.div_lt_iff_lt_mul P.pos).mpr (by omega)))
  split
  · exact Cutoff.upper_clip_factor (by omega) P (by omega) (by omega)
      (by rw [show 2*(2*q*p)=4*q*p by ring];omega)
      (fun _=>Cutoff.clip_pair_high Q E.big ((Nat.le_div_iff_mul_le P.pos).mpr (by omega))
        ((Nat.div_lt_iff_lt_mul P.pos).mpr (by omega)))
  exact Cutoff.trivial_clip (by rw [show 2*(2*q*p)=4*q*p by ring];omega)

theorem EdgeData.clipped_least (E:EdgeData q p a b) (h:ℕ):
    IsLeast {r|Cutoff.Clip (2*q*p) h r} (clipped q p a b h):=
  ⟨E.clipped_iff.mpr ⟨E.positive_clip h,dvd_rfl⟩,
    fun _ W=>Nat.le_of_dvd W.1 (E.clipped_iff.mp W).2⟩


end Torus.Duplex.Ridge.Palette
