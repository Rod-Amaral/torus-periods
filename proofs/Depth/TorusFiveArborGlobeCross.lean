import TorusFiveArborGlobePad
namespace Torus.Pencil.Arbor.Depth.Globe
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Fuse Torus.Pencil.Fuse.Wing Torus.Pencil.Fuse.Arbor
variable {x y d a b t n j k s : ℕ} {z : ℕ→ℤ} {C:Policy 3}
local notation "F" => ZMod 3
variable {i l r h u o : ZMod 3}
open Torus.Chain.Divide

theorem cross_late (z:ℕ→ℤ) (i r:F) (x d:ℕ):
    cross 3 (d+2) r (pad z) i x=0:=by
  apply sum_eq_zero
  intro l _
  apply sum_eq_zero
  intro y _
  apply ite_eq_right
  rintro ⟨N,U⟩
  have P:(3:ℤ)^(d+2)∣pad z (put l y)-pad z (put i x):=by
    have V:=Int.modEq_iff_dvd.mp U.symm
    have T:=((pow_dvd_pow _ (show d+2≤0+1+(d+2) by omega)).trans V)
    exact (dvd_sub_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).mp T
  have W:=pad_same P
  rw [put_cast,put_cast] at W
  exact N W

def unitAt (d:ℕ) (r i l:F) : Prop :=
  l≠i ∧ matchAt 3 d 0 r ((l.val:ℤ)-i.val) ((l.val:ℤ)^2-(i.val:ℤ)^2)

instance (d:ℕ) (r i l:F):Decidable (unitAt d r i l):=by unfold unitAt; infer_instance

theorem unit_at (D:d<2) (z:ℕ→ℤ) (x y:ℕ) (i l r:F) :
    (l≠i ∧ matchAt 3 d 0 r ((put l y:ℤ)-put i x) (pad z (put l y)-pad z (put i x))) ↔
      unitAt d r i l:=by
  rw [unitAt,pad_at,pad_at]
  have K:=ZMod.val_lt r
  unfold matchAt
  generalize r.val=k at *
  interval_cases d <;> interval_cases k <;>
    norm_num [Int.modEq_iff_dvd,put] <;> omega

theorem early_limit :
    ∀d:Fin 2,∀i r:F,r≠0→
    (∑l:F, if unitAt d.val r i l then 27 else 0)≤
    (if d.val=0 ∨ r=1 then 27 else 0):=by decide

theorem credit_early (C:Policy 3) (D:d<2) (x:ℕ) (r:F):
    credit C x d r=(if d=0 ∨ r=1 then 27 else 0):=by
  interval_cases d <;> simp [credit]

theorem cross_early (z:ℕ→ℤ) (C:Policy 3) (i:F) (x:ℕ) (D:d<2) (N:r≠0):
    cross 3 d r (pad z) i x≤credit C (put i x) d r:=by
  rw [credit_early C D]
  refine le_trans ?_ (early_limit ⟨d,D⟩ i r N)
  apply sum_le_sum
  intro l _
  simp_rw [unit_at D]
  by_cases K:unitAt d r i l <;> simp [K]

end Torus.Pencil.Arbor.Depth.Globe
