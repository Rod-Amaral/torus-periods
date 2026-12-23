import TorusFiveArborLastLimit
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

open Torus.Compression.Pivot.Majority.Rays.Fan

variable {r:ZMod p}

open Torus.Compression.Pivot.Majority.Rays.Fan.Tall
variable {h e : ℕ}

namespace Last
variable {c u v w : ℕ}

variable {α β γ ξ η : ZMod p}

def slot (p m x:ℕ) (α:ZMod p):ℕ:=x+p^m*α.val

def tint (p m:ℕ) (z:ℕ→ℤ) (x:ℕ) : ZMod p:=((z x/(p:ℤ)^m:ℤ):ZMod p)

def paint (p m:ℕ) (z:ℕ→ℤ) (x:ℕ) (α:ZMod p):ZMod p:=tint p m z (slot p m x α)

theorem slot_lt (X:x<p^m) (α:ZMod p):slot p m x α<p^(m+1):=by
  have K:=Nat.mul_le_mul_left (p^m) (ZMod.val_lt α)
  rw [pow_succ]
  unfold slot
  nlinarith

theorem slot_exact (N:β≠α):
    Exact p m ((slot p m x β:ℤ)-slot p m x α):=by
  have E:(slot p m x β:ℤ)-slot p m x α=(p:ℤ)^m*(β.val- (α.val:ℤ)):=by
    simp only [slot,Nat.cast_add,Nat.cast_mul,Nat.cast_pow];ring
  rw [E,Exact,pow_succ]
  refine ⟨dvd_mul_right _ _,?_⟩
  intro V
  have P:p≠0:=(prime p).ne_zero
  have H:= (mul_dvd_mul_iff_left (pow_ne_zero m (Int.natCast_ne_zero.mpr P))).mp V
  rw [←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff] at H
  exact N (by simpa using H.symm)

theorem tint_diff (V:(p:ℤ)^m∣z y-z x):
    Panel.Hits m (z y-z x) (tint p m z y-tint p m z x):=by
  obtain ⟨u,Q⟩:=V
  refine ⟨u,Q,?_⟩
  have E:z y=z x+(p:ℤ)^m*u:=by linear_combination Q
  have N:(p:ℤ)^m≠0:=pow_ne_zero m (Int.natCast_ne_zero.mpr (prime p).ne_zero)
  rw [tint,tint,E,Int.add_mul_ediv_left _ _ N,Int.cast_add,add_sub_cancel_left]

theorem tint_match {U:ℤ} (V:(p:ℤ)^(j+d)∣z y-z x) (E:(y:ℤ)-x=(p:ℤ)^j*U)
    (Q:tint p (j+d) z y-tint p (j+d) z x=r*(U:ZMod p)):
    matchAt p d j r ((y:ℤ)-x) (z y-z x):=by
  obtain ⟨a,A,T⟩:=tint_diff V
  have W:a≡r.val*U [ZMOD (p:ℤ)]:=by
    rw [← ZMod.intCast_eq_intCast_iff]
    simpa using T.trans Q
  rw [matchAt,A,E,show j+1+d=j+d+1 by omega,pow_succ,
    show (p:ℤ)^d*r.val*(p^j*U)=p^(j+d)*(r.val*U) by rw [pow_add];ring]
  exact W.mul_left'

theorem equal_tint (V:(p:ℤ)^m∣z y-z x) (E:tint p m z y=tint p m z x):
    (p:ℤ)^(m+1)∣z y-z x:=by
  obtain ⟨u,Q,A⟩:=tint_diff V
  rw [E,sub_self,ZMod.intCast_zmod_eq_zero_iff_dvd] at A
  rw [Q,pow_succ]
  exact mul_dvd_mul_left _ A

end Last

end Torus.Chain.Canopy
