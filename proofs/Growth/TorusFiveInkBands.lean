import TorusFiveInkFormula
namespace Torus.Duplex.Ridge.Palette
open Finset
variable {p:ℕ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem band17 (hp:p.Prime) (l:211≤p) (u:p≤239) :
    IsLeast {M | SetPeriod (34*p) M} (p^2*(2^12*17^4)) :=
  (least_at (q:=17) (a:=11) (b:=2) hp (by decide) (by decide) (by omega)
    (by
      have W:2*(288-p)/15≤10:=by rw [Nat.div_le_iff_le_mul_add_pred (by decide)];omega
      norm_num [Relay.check,meetFloor,packLoss];omega) (by norm_num;omega)
    (by norm_num;omega)).1

theorem band19 (hp:p.Prime) (l:293≤p) (u:p≤360) :
    IsLeast {M | SetPeriod (38*p) M} (p^2*(2^13*19^4)) :=
  (least_at (q:=19) (a:=12) (b:=2) hp (by decide) (by decide) (by omega)
    (by
      have W:2*(360-p)/17≤7:=by rw [Nat.div_le_iff_le_mul_add_pred (by decide)];omega
      norm_num [Relay.check,meetFloor,packLoss];omega) (by norm_num;omega)
    (by norm_num;omega)).1

theorem width7174 : IsLeast {M | SetPeriod 7174 M} 15230723854336 :=
  band17 (p:=211) (by decide) (by decide) (by decide)

theorem width11134 : IsLeast {M | SetPeriod 11134 M} 91651502317568 :=
  band19 (p:=293) (by decide) (by decide) (by decide)

#print axioms width7174
#print axioms width11134
end Torus.Duplex.Ridge.Palette
