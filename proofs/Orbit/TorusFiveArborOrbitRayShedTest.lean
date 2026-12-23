import TorusFiveArborOrbitRayShedWidth
namespace Torus.Duplex.Ridge.Peel
open Digits Ovals Finset Extension Near Tall Palette Torus.High
variable {a b d m n k p q t j r l:ℕ}
variable {x y h g z K M N:ℕ}


set_option maxRecDepth 8192 in
theorem at_117538:exactFormula 117538=1112047393740750848:=by
  have H:=exact_at (q:=17) (p:=3457) (a:=15) (b:=3)
    (by decide +kernel:Nat.Prime 3457) (by decide:Nat.Prime 17)
    (by decide) (by decide) (by unfold blocked;decide) (by decide) (by decide)
  norm_num at H
  exact H

theorem narrow_117538:17*(3457+1)≤2^15+(17+1)*(17^3-(3457+1)) ∧
    blocked 17 (3457+1) (2^15) (17^3):=by unfold blocked;decide

end Torus.Duplex.Ridge.Peel
