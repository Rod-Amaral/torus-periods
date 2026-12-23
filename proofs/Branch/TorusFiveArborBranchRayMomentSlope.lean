import TorusFiveArborBranchRayGlenLift
namespace Torus.Pencil.Arbor.Depth.BranchRay.Moment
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


def error (p d q:ℕ) (z:ℕ→ℤ) (x y:ℕ):ℤ:=
  z y-z x-(p:ℤ)^d*q*((y:ℤ)-x)

def digit (p d q:ℕ) (z:ℕ→ℤ) (x y:ℕ):ZMod p:=
  ↑(error p d q z x y / (p:ℤ)^(2+d))

def step (p x y:ℕ):ZMod p:=↑(((y:ℤ)-x)/p)

omit [Fact p.Prime] in
theorem test :Meets p d q z x y h ↔ (p:ℤ)^(h+d)∣error p d q z x y:=by
  rw [Meets,fits,Int.modEq_iff_dvd,←dvd_neg]
  simp [error]

theorem change (t:ℕ) (E:(p:ℤ)^1∣(y:ℤ)-x) (D:(q:F)=r):
    Meets p d q z x y 2 ↔ Meets p d (put r t) z x y 2:=by
  have P:(p:ℤ)^1∣(put r t:ℤ)-q:=by
    rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
    simp [D,put_cast]
  exact ⟨fun H=>Sheaf.alter H E P rfl,
    fun H=>Sheaf.alter H E (show (p:ℤ)^1∣(q:ℤ)-put r t from
      by rw [←neg_sub,dvd_neg];exact P) rfl⟩

theorem affine (E:(p:ℤ)^1∣(y:ℤ)-x) (M:Meets p d r.val z x y 2) (t:ℕ):
    digit p d (put r t) z x y=digit p d r.val z x y-(t:F)*step p x y:=by
  let D:=(p:ℤ)^(2+d)
  let a:=error p d r.val z x y / D
  let u:=((y:ℤ)-x)/p
  have A:D*a=error p d r.val z x y:=Int.mul_ediv_cancel' (test.mp M)
  have V:(p:ℤ)*u=(y:ℤ)-x:=Int.mul_ediv_cancel' (by rwa [pow_one] at E)
  have L:error p d (put r t) z x y=D*(a-t*u):=by
    rw [mul_sub,A,show D=(p:ℤ)^2*(p:ℤ)^d from pow_add _ _ _]
    unfold error put
    push_cast
    rw [←V]
    ring
  unfold digit step
  rw [L,Int.mul_ediv_cancel_left _ (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero)),
    Int.cast_sub,Int.cast_mul,Int.cast_natCast]

theorem detect (M:Meets p d q z x y 2) (N:Meets p d q z x v 2):
    digit p d q z x v=digit p d q z x y ↔ Meets p d q z y v 3:=by
  rw [digit,digit,←sub_eq_zero,←Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd,test,
    show 3+d=2+d+1 by omega,pow_succ]
  let D:=(p:ℤ)^(2+d)
  have E:error p d q z y v=D*(error p d q z x v/D-error p d q z x y/D):=by
    rw [mul_sub,Int.mul_ediv_cancel' (test.mp N),Int.mul_ediv_cancel' (test.mp M)]
    unfold error
    ring
  rw [E,mul_dvd_mul_iff_left (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero))]

end Torus.Pencil.Arbor.Depth.BranchRay.Moment
