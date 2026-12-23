import TorusFiveArborGlobeBudget
namespace Torus.Pencil.Arbor.Depth.Globe
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Fuse Torus.Pencil.Fuse.Wing Torus.Pencil.Fuse.Arbor
variable {x y d a b t n j k s : ℕ} {z : ℕ→ℤ} {C:Policy 3}
local notation "F" => ZMod 3
variable {i l r h u o : ZMod 3}
open Torus.Chain.Divide

open Torus.Pencil.Fuse.Envelope
def centre (z:ℕ→ℤ):ℤ:=pad z (put (0:F) 0)
theorem centre_at (z:ℕ→ℤ):centre z=27*z 0:=by simp [centre,pad_at]

theorem far_zero (z:ℕ→ℤ) (d:ℕ) (r:F):
    farther (pad z) 0 (centre z) (d+2) r=0:=by
  have E (l:F) (N:l≠0) (u:F):Wing.strip (pad z) l (centre z) (d+2) u=0:=by
    unfold Wing.strip bulk Wing.hits
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    apply sum_eq_zero
    intro k _
    apply ite_eq_right
    intro W
    have H:centre z ≡ augment (centre z) (d+2) u [ZMOD (3:ℤ)^(d+2)]:=by
      rw [Int.modEq_iff_dvd,augment,add_sub_cancel_left]
      exact dvd_mul_right _ _
    have B:=Int.modEq_iff_dvd.mp (H.trans
      (W.symm.of_dvd (pow_dvd_pow _ (show d+2≤d+2+1 by omega))))
    have S:=pad_same B
    rw [addr,put_cast,put_cast] at S
    exact N S
  rw [farther,E _ (by decide),E _ (by decide),zero_add]

theorem outer_zero (P:Prefix 3 3 (d+1) z) (i:F) (R:r≠0):
    Wing.outside (pad z) 0 i (centre z) (d+2) r=0:=by
  have E (l:F) (u:F) (N:u≠0):tag (pad z) 0 l (centre z) (d+2+1) u=0:=by
    unfold tag Wing.hits
    apply sum_eq_zero
    intro j _
    apply sum_eq_zero
    intro k _
    apply ite_eq_right
    intro W
    have X:=put_lt l (put_lt j (show k.val<3^1 from ZMod.val_lt k))
    have U:=P _ X 0 (by decide)
    have D:pad z (addr 0 l j k) ≡ centre z [ZMOD (3:ℤ)^(d+2+1+1)]:=by
      rw [Int.modEq_iff_dvd,centre_at,addr,pad_at,ZMod.val_zero,Nat.cast_zero,
        zero_pow (by decide:2≠0),zero_add,←mul_sub,show d+2+1+1=3+(d+1) by omega,pow_add]
      exact mul_dvd_mul_left _ U
    have V:=Int.modEq_iff_dvd.mp (D.symm.trans W)
    rw [augment,add_sub_cancel_left,pow_succ'] at V
    rw [mul_comm (3:ℤ)] at V
    have T:(3:ℤ)∣u.val:=(mul_dvd_mul_iff_left (by positivity)).mp V
    have O: (u.val:F)=0:=by
      rw [←Int.cast_natCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact T
    exact N (by simpa using O)
  rw [split_cost,far_zero,nearer,E _ _ R,E _ _ (neg_ne_zero.mpr R)]


end Torus.Pencil.Arbor.Depth.Globe
