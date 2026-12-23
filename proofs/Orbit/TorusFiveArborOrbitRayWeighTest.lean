import TorusFiveArborOrbitRayWeighWidth
namespace Torus.Duplex.Ridge.Weighted
open Digits Ovals Finset Extension Near Tall Palette Torus.High
variable {a b d m n k p q t j r l:ℕ}
variable {x y h g z K M N:ℕ}


theorem at_46562:exactFormula 46562=17067762238128128:=by
  have H:=exact_at (q:=31) (p:=751) (a:=14) (b:=2) (by decide +kernel:Nat.Prime 751) (by decide +kernel:Nat.Prime 31)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num at H
  exact H

set_option maxRecDepth 8192 in
theorem at_117742:exactFormula 117742=1115910902332325888:=by
  have H:=exact_at (q:=17) (p:=3463) (a:=15) (b:=3) (by decide +kernel:Nat.Prime 3463) (by decide +kernel:Nat.Prime 17)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num at H
  exact H

theorem narrow_46562:2^14+(31+1)*(31^2-(751+1))<31*(751+1) ∧
    31*(751+1)≤2^14+(31-1)*(31^2-(751+1)+4*scraps 31 2 (751+1)):=by decide

theorem narrow_117742:2^15+(17+1)*(17^3-(3463+1))<17*(3463+1) ∧
    17*(3463+1)≤2^15+(17-1)*(17^3-(3463+1)+4*scraps 17 3 (3463+1)):=by decide

end Torus.Duplex.Ridge.Weighted
