import TorusFiveMeldFormula
namespace Torus.Duplex.Ridge.Meld
open Digits Ovals Finset
variable {a b d m n k p q t j r l:ℕ} {u v w:ZMod q} {x y:ZMod 2}

set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

theorem band23 (hp:p.Prime) (l:455≤p) (u:p≤528) :
    IsLeast {M | SetPeriod (46*p) M} (p^2*(2^14*23^4)) :=
  interval (q:=23) (a:=13) (b:=2) hp (by decide) (by decide) (by omega)
    (by norm_num;omega) (by norm_num;omega) (by norm_num;omega)

theorem width21022 : IsLeast {M | SetPeriod 21022 M} 957554901139456 :=
  band23 (p:=457) (by decide) (by decide) (by decide)

theorem width24058 : IsLeast {M | SetPeriod 24058 M} 1254107199717376 :=
  band23 (p:=523) (by decide) (by decide) (by decide)

#print axioms width21022
#print axioms width24058
end Torus.Duplex.Ridge.Meld
