import TorusFiveArborGlobeFar
namespace Torus.Pencil.Arbor.Depth.Globe
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Fuse Torus.Pencil.Fuse.Wing Torus.Pencil.Fuse.Arbor
variable {x y d a b t n j k s : ℕ} {z : ℕ→ℤ} {C:Policy 3}
local notation "F" => ZMod 3
variable {i l r h u o : ZMod 3}
open Torus.Chain.Divide
open Torus.Pencil.Fuse.Envelope

abbrev Valid (b:ℕ) (z:ℕ→ℤ) (C:Policy 3) :=Window.Plan (pad z) (b+2) (credit C)
abbrev panel (z:ℕ→ℤ) (C:Policy 3) (d:ℕ) :=
  Window.layout (pad z) (credit C) 0 (centre z) (d+2)
abbrev tile (z:ℕ→ℤ) (d:ℕ) (i:F) :=
  arr (pad z) 0 i (centre z) (d+2)

theorem at_centre (E:Valid b z C) (D:d≤b+2) (R:r≠0):
    Window.fund (pad z) (credit C) (centre z) d r=credit C 0 d r:=by
  exact Window.account_at E (by decide:0<81) D (.inl R) (Int.ModEq.refl _)

theorem caps (E:Valid b z C) (D:d≤b) (R:r≠0):
    Window.fund (pad z) (credit C) (centre z) (d+2) r=3*C 0 d r:=by
  rw [at_centre E (by omega) R]
  rfl

theorem quota (E:Valid b z C) (D:d≤b) (R:r≠0):
    Window.avail (pad z) (credit C) 0 (centre z) (d+2) r=C 0 d r:=by
  rw [Window.avail,caps E D R,far_zero]
  omega

theorem room (E:Valid b z C) (D:d≤b) (P:Prefix 3 3 (d+1) z) (i:F) (R:r≠0):
    Window.roomAt (pad z) (credit C) 0 i (centre z) (d+2) r=C 0 d r/3:=by
  rw [Window.roomAt,caps E D R,outer_zero P i R]
  omega

theorem code (E:Valid b z C) (D:d≤b) (P:Prefix 3 3 (d+1) z) (i u:F):
    panel z C d i u=childKey (tile z d i) (C 0 d 1/3) (C 0 d 2/3) u:=by
  unfold panel Window.layout Window.nextType
  rw [room E D P i one_ne_zero,room E D P i (by decide:(2:F)≠0)]

theorem prepaid (E:Valid b z C) (X:C 0 0 1=9) (Y:C 0 0 2=9):
    Window.paid (pad z) (credit C) (centre z) 3=135:=by
  rw [Window.pay_next,Window.pay_next,Window.pay_next]
  change 0+_+_+_=135
  simp only [at_centre E (by omega:0≤b+2) one_ne_zero,
    at_centre E (by omega:0≤b+2) (by decide:(2:F)≠0),
    at_centre E (by omega:1≤b+2) one_ne_zero,
    at_centre E (by omega:1≤b+2) (by decide:(2:F)≠0),
    caps E (Nat.zero_le b) one_ne_zero,caps E (Nat.zero_le b) (by decide:(2:F)≠0),X,Y]
  rfl

end Torus.Pencil.Arbor.Depth.Globe
