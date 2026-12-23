import TorusFiveArborGlobeCaps
namespace Torus.Pencil.Arbor.Depth.Globe
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Fuse Torus.Pencil.Fuse.Wing Torus.Pencil.Fuse.Arbor
variable {x y d a b t n j k s : ℕ} {z : ℕ→ℤ} {C:Policy 3}
local notation "F" => ZMod 3
variable {i l r h u o : ZMod 3}
open Torus.Chain.Divide
open Torus.Pencil.Fuse.Envelope

theorem row_one (E:Valid b z C) (X:C 0 0 1=9) (Y:C 0 0 2=9) (B:3≤b):
    fitsRow (panel z C 0) (C 0 1 1) (C 0 1 2) (54-C 0 1 1-C 0 1 2) id:=by
  have K:=Window.earlyRow (d:=2) E (by omega) 0 (centre z)
  rw [quota E (by omega:1≤b) one_ne_zero,quota E (by omega:1≤b) (by decide:(2:F)≠0)] at K
  have S:Window.remain (pad z) (credit C) 0 (centre z) 3=54-C 0 1 1-C 0 1 2:=by
    rw [Window.remain,Window.pay_next,prepaid E X Y,caps E (by omega:1≤b) one_ne_zero,
        caps E (by omega:1≤b) (by decide:(2:F)≠0),far_zero]
    omega
  rw [S] at K
  exact K

theorem row_two (E:Valid b z C) (X:C 0 0 1=9) (Y:C 0 0 2=9) (B:3≤b):
    fitsRow (panel z C 1) (C 0 2 1) (C 0 2 2) (54-C 0 1 1-C 0 1 2-C 0 2 1-C 0 2 2) id:=by
  have K:=Window.earlyRow (d:=3) E (by omega) 0 (centre z)
  rw [quota E (by omega:2≤b) one_ne_zero,quota E (by omega:2≤b) (by decide:(2:F)≠0)] at K
  have S:Window.remain (pad z) (credit C) 0 (centre z) 4=
      54-C 0 1 1-C 0 1 2-C 0 2 1-C 0 2 2:=by
    rw [Window.remain,Window.pay_next,Window.pay_next,prepaid E X Y,
      caps E (by omega:1≤b) one_ne_zero,caps E (by omega:1≤b) (by decide:(2:F)≠0),
      caps E (by omega:2≤b) one_ne_zero,caps E (by omega:2≤b) (by decide:(2:F)≠0),far_zero]
    omega
  rw [S] at K
  exact K

theorem row_final (E:Valid 3 z C):
    fitsRow (panel z C 1) (C 0 2 1) (C 0 2 2) 27 id:=by
  have K:=Window.lastRow (d:=3) E 0 (centre z)
  rw [quota E (by decide:2≤3) one_ne_zero,quota E (by decide:2≤3) (by decide:(2:F)≠0)] at K
  exact K

end Torus.Pencil.Arbor.Depth.Globe
