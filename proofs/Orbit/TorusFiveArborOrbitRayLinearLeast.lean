import TorusFiveArborOrbitRaySixLinear
namespace Torus.Duplex.Partial
open Digits Ovals Finset Near
variable {p a b k t n d L:ℕ}

theorem extra_linear (P:p.Prime) (Y:129*shortage b p+257≤p)
    (T:2^a+2*3^b<4*(p+1-shortage b p) ∨ 9*2^a+13*3^b<30*(p+1-shortage b p))
    (H:IsPeriod (6*p) L):a<L.factorization 2:=by
  by_contra! h
  have B:=Trit.prime_lower (b:=b) P (by omega) (by unfold shortage Trit.limit at Y;omega)
  have D:=small_two P (by omega) H h b
  have F:=six_linear (a:=a) (b:=b) P Y (by unfold shortage;omega)
  omega

theorem linear_formula (P:p.Prime) (Y:129*shortage b p+257≤p)
    (T:3^b<p+1) (E:2*(p+1)≤3*3^b) (W:3*(p+1)≤2*2^lo p)
    (Q:2^lo p+2*3^b<4*(p+1-shortage b p) ∨ 9*2^lo p+13*3^b<30*(p+1-shortage b p)):
    exactFormula (6*p)=baseHeight p*2*p^2:=by
  have H:=closed_all_widths (6*p) (by omega)
  rw [detFormula_eq] at H
  exact Nat.dvd_antisymm (ceiling P (by omega) W (middle T E).2)
    (extra P (by omega) (extra_linear P Y Q ((setPeriod_iff (by omega)).mp H.1.1)))

theorem linear_least (P:p.Prime) (Y:129*shortage b p+257≤p)
    (T:3^b<p+1) (E:2*(p+1)≤3*3^b) (W:3*(p+1)≤2*2^lo p)
    (Q:2^lo p+2*3^b<4*(p+1-shortage b p) ∨ 9*2^lo p+13*3^b<30*(p+1-shortage b p)):
    IsLeast {L|SetPeriod (6*p) L} (baseHeight p*2*p^2) ∧
      ∀L,SetPeriod (6*p) L → baseHeight p*2*p^2∣L:=by
  have H:=closed_all_widths (6*p) (by omega)
  rwa [detFormula_eq,linear_formula P Y T E W Q] at H
end Torus.Duplex.Partial
