import TorusFiveArborGlobeRow
namespace Torus.Pencil.Arbor.Depth.Globe
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Fuse Torus.Pencil.Fuse.Wing Torus.Pencil.Fuse.Arbor
variable {x y d a b t n j k s : ℕ} {z : ℕ→ℤ} {C:Policy 3}
local notation "F" => ZMod 3
variable {i l r h u o : ZMod 3}
open Torus.Chain.Divide
def pad (z:ℕ→ℤ) (x:ℕ):ℤ:=((x:F).val:ℤ)^2+27*z (x/3)
def credit (C:Policy 3) : Policy 3 :=
  fun x d r=>match d with
  | 0=>27
  | 1=>if r=1 then 27 else 0
  | d+2=>3*C (x/3) d r

theorem pad_at (z:ℕ→ℤ) (i:F) (x:ℕ):
    pad z (put i x)=(i.val:ℤ)^2+27*z x:=by rw [pad,put_cast,put_div]

theorem separate : ∀i l:F,(9:ℤ)∣(l.val:ℤ)^2-(i.val:ℤ)^2→l=i:=by decide


theorem pad_same (D:(3:ℤ)^(d+2)∣pad z y-pad z x): (y:F)=(x:F):=by
  have E:(9:ℤ)∣pad z y-pad z x:=(pow_dvd_pow _ (by omega:2≤d+2)).trans D
  unfold pad at E
  exact separate _ _ (by omega)

theorem local_credit (E:Account 3 3 b 2 z C) (D:(3:ℤ)^(d+1)∣pad z y-pad z x) (r:F):
    credit C x d r=credit C y d r:=by
  match d with
  | 0|1=>rfl
  | d+2=>
    have H:=pad_same (d:=d+1) D
    unfold pad at D
    rw [H,add_sub_add_left_eq_sub,←mul_sub,pow_add _ d 3] at D
    rw [mul_comm _ ((3:ℤ)^3)] at D
    have H':(3:ℤ)^d∣z (y/3)-z (x/3):=(mul_dvd_mul_iff_left (by decide:(27:ℤ)≠0)).mp D
    simp only [credit,E.local_eq H']

theorem pad_lip (L:Lip 3 z):Lip 3 (pad z):=by
  intro j x y D
  cases j with
  | zero=>simp
  | succ j=>
    generalize hx:(x:F)=i at *
    generalize hy:(y:F)=l at *
    have U:put i (x/3)=x:=by rw [←hx,put_self]
    have V:put l (y/3)=y:=by rw [←hy,put_self]
    generalize x/3=a at U
    generalize y/3=c at V
    subst x y
    have P:l=i:=Torus.Pencil.Arbor.Depth.Lens.same_input D
    subst l
    rw [dx,pow_succ'] at D
    have T:=L ((mul_dvd_mul_iff_left (by decide:(3:ℤ)≠0)).mp D)
    rw [pad_at,pad_at,add_sub_add_left_eq_sub,←mul_sub,pow_succ']
    exact mul_dvd_mul (by decide:(3:ℤ)∣27) T

theorem sub_diff (L:Lip 3 z) (i:F) (x y:ℕ):
    child (pad z) i y-child (pad z) i x=9*(z y-z x):=by
  have H:=dy (pad_lip L) (i:=i) (x:=x) (y:=y)
  rw [pad_at,pad_at] at H
  omega

theorem sub_early (L:Lip 3 z) (H:d<2) (N:r≠0) (X:x<27) (i:F):
    load 3 d r (child (pad z) i) x=0:=by
  have D:Deep 3 0 (0+(2+1)) 2 (child (pad z) i):=by
    intro x _ y _ j _ J
    rw [sub_diff L,pow_add,mul_comm]
    exact mul_dvd_mul (by decide:(3:ℤ)^2∣9) (L J)
  have I:Peaks.Within 3 2 0 0 (child (pad z) i) (child (pad z) i) 0:=by
    refine ⟨by simp,?_⟩
    intro a _ c _
    simp
  exact D.silent I _ X _ H _ N

theorem sub_shift (L:Lip 3 z) (d x:ℕ) (i r:F):
    load 3 (d+2) r (child (pad z) i) x=load 3 d r z x:=by
  apply sum_congr rfl
  intro y _
  rw [sub_diff L,show (9:ℤ)=↑(3:ℕ)*↑(3:ℕ) by decide,mul_assoc,shift_wt,shift_wt]

end Torus.Pencil.Arbor.Depth.Globe
