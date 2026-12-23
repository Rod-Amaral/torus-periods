import TorusFiveArborFalconBlock
import TorusFiveArborGroupThree
namespace Torus.Pencil.Arbor.Depth.Keel
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a d b x y k n t u m j q r e v w : ℕ} {z g f : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l h ρ σ A B : F}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section

def fill (i:F) (f g:ℕ→ℤ) (x:ℕ) : ℤ :=
  if (x:F)=i then 1+9*g (x/3) else 3*f x

theorem down (H:Lip 3 g) (E:(x:F)=(y:F))
    (Q:(3:ℤ)^k∣(y:ℤ)-x) : (3:ℤ)^(k+1)∣ 9*(g (y/3)-g (x/3)) := by
  cases k with
  | zero=>norm_num;exact dvd_mul_of_dvd_left (by decide) _
  | succ k=>
    have D:x%3=y%3:=by simpa using congrArg ZMod.val E
    rw [Digits.diff_digit D.symm,pow_succ'] at Q
    have V:=H (Int.dvd_of_mul_dvd_mul_left (by decide:(3:ℤ)≠0) Q)
    rw [show k+1+1=2+k by omega,pow_add]
    exact mul_dvd_mul_left _ V

theorem tied (L:Lip 3 f) (G:Lip 3 g) (E:((x:F)=i ↔ (y:F)=i))
    (Q:(3:ℤ)^k ∣ (y:ℤ)-x) :
    (3:ℤ)^(k+1) ∣ fill i f g y - fill i f g x := by
  by_cases X:(x:F)=i
  · rw [fill,fill,ite_eq_left X,ite_eq_left (E.mp X),add_sub_add_left_eq_sub,←mul_sub]
    exact down G (X.trans (E.mp X).symm) Q
  have Y := mt E.mpr X
  rw [fill,fill,ite_eq_right X,ite_eq_right Y,←mul_sub,pow_succ']
  exact mul_dvd_mul_left _ (L Q)

theorem lipFill (L:Lip 3 f) (G:Lip 3 g) (i:F) : Lip 3 (fill i f g) := by
  intro k x y Q
  cases k with
  | zero=>simp
  | succ k=>
    have E:(x:F)=(y:F):=by
      have W:(3:ℤ)∣(y:ℤ)-x:=(dvd_pow_self _ (Nat.succ_ne_zero k)).trans Q
      have T:= (ZMod.intCast_zmod_eq_zero_iff_dvd ((y:ℤ)-x) 3).mpr W
      simpa [sub_eq_zero,eq_comm] using T
    exact (pow_dvd_pow _ (Nat.le_succ _)).trans (tied L G (by rw [E]:((x:F)=i ↔ (y:F)=i)) Q)

theorem far (E:¬((x:F)=i ↔ (y:F)=i)) :
    ¬ (3:ℤ)^2 ∣ 3*fill i f g y-3*fill i f g x := by
  unfold fill
  split_ifs with X Y Y <;>first|tauto|omega

end

end Torus.Pencil.Arbor.Depth.Keel
