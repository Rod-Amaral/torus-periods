import TorusFiveArborOrbitRayTwinWindow
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}

variable {b₀ b₁ u₀ v₀ w₀ h₀ t₀ x₀ y₀ z₀ k₀ D A K:ℕ} {S:Finset ℕ}

open Duplex


open Duplex.Partial

theorem twin_formula (P:p.Prime) (W:129*d+257≤p)
    (L:3*(p+1)≤2*2^Duplex.lo p+d+1)
    (Y:129*shortage b p+257≤p)
    (T:3^b<p+1) (E:2*(p+1)≤3*3^b)
    (Q:2^Duplex.lo p+2*3^b<4*(p+1-shortage b p) ∨
       9*2^Duplex.lo p+13*3^b<30*(p+1-shortage b p)):
    exactFormula (6*p)=baseHeight p*2*p^2:=by
  have B:=twin_upper P W L (middle T E).2
  have H:=formula_period (6*p) (by omega)
  exact Nat.dvd_antisymm B (extra P (by omega) (extra_linear P Y Q H.1.1))

theorem twin_set (P:p.Prime)
    (W:129*(3*(p+1)-2*2^Duplex.lo p-1)+257≤p)
    (Y:129*shortage b p+257≤p)
    (T:3^b<p+1) (L:2*2^Duplex.lo p<3*(p+1)):
    IsLeast {r|SetPeriod (6*p) r} (baseHeight p*2*p^2) ∧
      ∀r,SetPeriod (6*p) r → baseHeight p*2*p^2∣r:=by
  have E:2*(p+1)≤3*3^b:=by unfold shortage Trit.limit at Y;omega
  have V:=twin_formula P W (by omega) Y T E (Or.inl (by omega))
  rw [←V]
  exact all_widths _ (by omega:1<6*p)

end Torus.High
