import TorusFiveArborPlusCeiling
namespace Torus.Duplex.Partial
open Digits Ovals Finset
variable {p a b k t n u v w : ℕ}

theorem scale (big:2984≤p) (edge:p=3^b+2) :
    mid p=b+1 ∧ 2*(p+1)≤3^mid p:=by
  have E:¬mid p≤b:=by
    intro w
    have :=(east_bound p).trans (Nat.pow_le_pow_right (by decide) w)
    omega
  have F:mid p≤b+1:=(Nat.clog_le_iff_le_pow (by decide:1<3)).mpr (by rw [pow_succ];omega)
  have D:mid p=b+1:=by omega
  exact ⟨D,by rw [D,pow_succ];omega⟩

theorem peak_at_base (hp:p.Prime) (big:2984≤p) (edge:p=3^b+2) :
    IsLeast {T:ℕ | 0<T ∧ PeakPeriod p T} (baseHeight p):=by
  have W:=west_bound p
  have V:=(scale big edge).2
  have C:=corner hp (by omega) (by omega)
  have Y:=peak_least hp (by omega)
  rwa [peak,ite_eq_left C] at Y

theorem missing_two (hp:p.Prime) (big:2984≤p) (edge:p=3^b+2)
    (gap:2^lo p+34<2*(p+1)) :
    baseHeight p*2*p^2∣exactFormula (6*p):=by
  have H:=closed_all_widths (6*p) (by omega)
  rw [detFormula_eq] at H
  exact extra hp (by omega) (beyond_peak (b:=b) hp big (by omega) (Or.inl (by omega))
    ((setPeriod_iff (by omega)).mp H.1.1))

theorem formula (hp:p.Prime) (big:2984≤p) (edge:p=3^b+2)
    (gap:2^lo p+34<2*(p+1)) (room:3*(p+1)≤2*2^lo p) :
    exactFormula (6*p)=baseHeight p*2*p^2:=
  Nat.dvd_antisymm (ceiling hp (by omega) room (scale big edge).2) (missing_two hp big edge gap)

theorem least (hp:p.Prime) (big:2984≤p) (edge:p=3^b+2)
    (gap:2^lo p+34<2*(p+1)) (room:3*(p+1)≤2*2^lo p) :
    IsLeast {L | SetPeriod (6*p) L} (baseHeight p*2*p^2) ∧
      ∀L,SetPeriod (6*p) L → baseHeight p*2*p^2∣L:=by
  have H:=closed_all_widths (6*p) (by omega)
  rwa [detFormula_eq,formula hp big edge gap room] at H
end Torus.Duplex.Partial
