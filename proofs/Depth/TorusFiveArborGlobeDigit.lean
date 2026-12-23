import TorusFiveArborBranchRayEarlyLow
import TorusFiveArborBranchRayGridFirst
import TorusFiveArborGlobeUsed
namespace Torus.Pencil.Arbor.Depth.Globe
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Fuse Torus.Pencil.Fuse.Wing Torus.Pencil.Fuse.Arbor
variable {x y d a b t n j k s : ℕ} {z : ℕ→ℤ} {C:Policy 3}
local notation "F" => ZMod 3
variable {i l r h u o : ZMod 3}
open Torus.Chain.Divide
open Torus.Pencil.Fuse.Envelope
variable {f:ℕ→ZMod 3} {v w m:ZMod 3}
theorem colored (b:Prefix 3 3 d z) : ∃ f, Tint 3 3 d z f ∧ f 0=0 := by
  let w (x:ℕ) := (z x-z 0)/(↑(3:ℕ):ℤ)^d
  have rep (x:ℕ) (hx:x<3^3) : (↑(3:ℕ):ℤ)^d*w x=z x-z 0 :=
    Int.mul_ediv_cancel' (b _ (Nat.pow_pos (prime 3).pos) _ hx)
  refine ⟨fun x => (w x:F),?_,by simp [w]⟩
  intro x hx y hy
  rw [show z y-z x=(↑(3:ℕ):ℤ)^d*(w y-w x) by rw [mul_sub,rep y hy,rep x hx];ring,pow_succ]
  apply Int.ModEq.mul_left'
  rw [←ZMod.intCast_eq_intCast_iff]
  simp


theorem member (T:Tint 3 3 (d+1) z f) (J:f 0=0) (i l v u:F):
    v∈Wing.part (pad z) 0 i (centre z) (d+2) l u ↔ f (put i (put l v.val))=u:=by
  let x:=put i (put l v.val)
  have X:x<27:=put_lt i (put_lt l (Trio.val_lt v))
  have U:=T 0 (by decide) x X
  rw [J,ZMod.val_zero,Nat.cast_zero,sub_zero] at U
  have D:pad z (addr 0 i l v)≡addDigit (centre z) (d+2) (f x) [ZMOD (3:ℤ)^(d+2+1+2)]:=by
    rw [addr,pad_at,ZMod.val_zero,Nat.cast_zero,zero_pow (by decide:2≠0),zero_add,addDigit,centre_at,
      show d+2+1+2=3+(d+1+1) by omega,show d+2+2=3+(d+1) by omega,pow_add _ 3 (d+1),pow_add _ 3 (d+1+1)]
    change 27*z x ≡ 27*z 0 + 27*(3:ℤ)^(d+1)*(f x).val [ZMOD 27*(3:ℤ)^(d+1+1)]
    rw [mul_assoc,←mul_add]
    apply Int.ModEq.mul_left'
    rw [Int.modEq_iff_dvd] at U ⊢
    convert U using 1
    ring
  rw [Wing.part,Wing.take,mem_filter,and_iff_right (mem_univ _)]
  constructor
  · intro B
    have H:=Int.modEq_iff_dvd.mp (D.symm.trans B)
    rw [addDigit,addDigit,add_sub_add_left_eq_sub,←mul_sub,show d+2+1+2=d+2+2+1 by omega,
      pow_succ,Int.mul_dvd_mul_iff_left (by positivity)] at H
    rw [←Int.modEq_iff_dvd] at H
    have R:((f x).val:F)=u.val:=by
      simpa only [Int.cast_natCast] using (ZMod.intCast_eq_intCast_iff _ _ 3).mpr H
    simpa [x] using R
  intro W
  exact (show f x=u from W) ▸ D

theorem root_iff (T:Tint 3 (a+1) 0 z f) (v w:F):
    f v.val=f w.val ↔ root 3 z v=root 3 z w:=by
  have A:3≤3^(a+1):=Nat.le_self_pow (by omega) _
  rw [T.diff ((ZMod.val_lt v).trans_le A) ((ZMod.val_lt w).trans_le A),
    pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
  rfl

end Torus.Pencil.Arbor.Depth.Globe
