import TorusFiveRelayForce
import TorusFiveRelaySix
namespace Torus.Duplex.Ridge.Relay
open Finset
variable {p:ℕ}
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

theorem band (hp:p.Prime) (l:447≤p) (u:p≤528) :
    IsLeast {M | SetPeriod (46*p) M} (p^2*(2^14*23^4)) :=
  (least_at (q:=23) (a:=13) (b:=2) hp (by decide) (by decide) (by omega)
    (by
      have W:2*(528-p)/21≤7:=by rw [Nat.div_le_iff_le_mul_add_pred (by decide)];omega
      norm_num [check,meetFloor,packLoss]
      omega) (by norm_num;omega) (by norm_num;omega)).1

theorem width20654 : IsLeast {M | SetPeriod 20654 M} 924323437625344 :=
  band (p:=449) (by decide) (by decide) (by decide)

theorem width41122 : IsLeast {M | SetPeriod 41122 M} 11650227252789248 :=
  (least_at (q:=29) (a:=14) (b:=2) (p:=709) (by decide) (by decide) (by decide)
    (by decide) (by unfold check;decide +kernel) (by decide) (by decide)).1

theorem fresh : ¬Fair.tight 673 ∧ ¬Fair.tight 2153 ∧ ¬window 23 449 ∧ ¬window 29 709 := by
  unfold Fair.tight window Short
  decide +kernel

#print axioms fresh
#print axioms width20654
#print axioms width41122
end Torus.Duplex.Ridge.Relay
