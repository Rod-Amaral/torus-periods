import TorusFiveMeldForce
namespace Torus.Duplex.Ridge.Meld
open Digits Ovals Finset
variable {a b d m n k p q t j r l:ℕ} {u v w:ZMod q} {x y:ZMod 2}

open Extension
theorem exact_at (hp:p.Prime) (hq:q.Prime) (big:23≤q) (large:12*q+4≤p)
    (short:Short q p a b) (sa:q*(p+1)≤2^(a+1)) (sb:p+1≤q^b) :
    exactFormula (2*q*p)=p^2*(2^(a+1)*q^(b+2)) :=
  Nat.dvd_antisymm (ceiling hp hq (by omega) large sa sb) (divides hp hq big large short sa sb)

theorem least_at (hp:p.Prime) (hq:q.Prime) (big:23≤q) (large:12*q+4≤p)
    (short:Short q p a b) (sa:q*(p+1)≤2^(a+1)) (sb:p+1≤q^b) :
    IsLeast {M | SetPeriod (2*q*p) M} (p^2*(2^(a+1)*q^(b+2))) ∧
    ∀M, SetPeriod (2*q*p) M → p^2*(2^(a+1)*q^(b+2))∣M := by
  have hm : 1<2*q*p := one_lt_mul_of_lt_of_le (by omega) hp.one_lt.le
  have H := closed_all_widths (2*q*p) hm
  rwa [detFormula_eq,exact_at hp hq big large short sa sb] at H


end Torus.Duplex.Ridge.Meld
