import TorusFiveArborBranchRayTideRotate
namespace Torus.Pencil.Arbor.Depth.BranchRay.Tide
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Arbor.Depth.Sector Torus.Pencil.Arbor.Depth.BranchRay
variable {p a b j k t d h s n x y q w v : ℕ} [Fact p.Prime] {z g:ℕ→ℤ}
local notation "F" => ZMod p
variable {i l r u o : ZMod p} {U V:Finset ℕ}
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {σ:ℕ→ℕ}
variable {f:ℕ→ZMod p} {v₁ v₂:ZMod p}
open Torus.Pencil.Arbor.Depth.Reciprocal
variable {e c q' w' : ℕ} {X Z:ℤ}

open Torus.Pencil.Arbor.Depth.BranchRay.Moment

def trit (p d q j:ℕ) (z:ℕ→ℤ) (x y:ℕ):ZMod p:=
  ↑(Moment.error p d q z x y / (p:ℤ)^(j+1+d))

theorem affine (E:(p:ℤ)^1∣(y:ℤ)-x) (M:Meets p d q z x y (j+1))
    (L:(q':ℤ)-q=(p:ℤ)^j*X):
    trit p d q' j z x y=trit p d q j z x y-(X:F)*Moment.step p x y:=by
  let D:=(p:ℤ)^(j+1+d)
  let a:=Moment.error p d q z x y / D
  let v:=((y:ℤ)-x)/p
  have A:D*a=Moment.error p d q z x y:=Int.mul_ediv_cancel' (Moment.test.mp M)
  have V:(p:ℤ)*v=(y:ℤ)-x:=Int.mul_ediv_cancel' (by rwa [pow_one] at E)
  have K:Moment.error p d q' z x y=D*(a-X*v):=by
    rw [mul_sub,A,show D=(p:ℤ)^(j+1)*(p:ℤ)^d from pow_add _ _ _,pow_succ]
    unfold Moment.error
    rw [←V,show (q':ℤ)=q+(p:ℤ)^j*X by omega]
    ring
  unfold trit Moment.step
  rw [K,Int.mul_ediv_cancel_left _ (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero)),
    Int.cast_sub,Int.cast_mul]

theorem detect (M:Meets p d q z x y (j+1)) (N:Meets p d q z x v (j+1)):
    trit p d q j z x v=trit p d q j z x y ↔ Meets p d q z y v (j+2):=by
  rw [trit,trit,←sub_eq_zero,←Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd,Moment.test,
    show j+2+d=j+1+d+1 by omega,pow_succ]
  let D:=(p:ℤ)^(j+1+d)
  have E:Moment.error p d q z y v=D*(Moment.error p d q z x v/D-Moment.error p d q z x y/D):=by
    rw [mul_sub,Int.mul_ediv_cancel' (Moment.test.mp N),Int.mul_ediv_cancel' (Moment.test.mp M)]
    unfold Moment.error
    ring
  rw [E,mul_dvd_mul_iff_left (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero))]

theorem zero (M:Meets p d q z x v (j+1)):
    trit p d q j z x v=0 ↔ Meets p d q z x v (j+2):=by
  have T:Meets p d q z x x (j+1):=by rw [Moment.test];simp [Moment.error]
  simpa [trit,Moment.error] using detect T M

end Torus.Pencil.Arbor.Depth.BranchRay.Tide
