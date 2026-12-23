import TorusFiveArborOrbitRaySpaceFit
namespace Torus.Duplex.Partial
open Digits Ovals Finset Near
variable {p b:ℕ}

theorem closed_edge (P:p.Prime) (Y:273*shortage b p+414≤p)
    (T:3^b<p+1) (E:2*(p+1)≤3*3^b) (W:3*(p+1)≤2*2^lo p)
    (Q:2^lo p+2*3^b<4*(p+1-shortage b p) ∨ 9*2^lo p+13*3^b<30*(p+1-shortage b p)):
    IsLeast {L|SetPeriod (6*p) L} (baseHeight p*2*p^2) ∧
      ∀L,SetPeriod (6*p) L → baseHeight p*2*p^2∣L:=
  fit_least P Y (space_fit (by decide) (six_space _ Y)) T E W Q
end Torus.Duplex.Partial
