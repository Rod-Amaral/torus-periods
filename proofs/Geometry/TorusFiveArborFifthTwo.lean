import TorusFiveArborFifthBudget
namespace Torus.Pencil.Trio.Reach
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

open Torus.Pencil.Trio.Gain
variable {h m:ZMod 3} {p q:ℤ} {W:ℕ→ℤ}

namespace Fifth
open Torus.Pencil.Arbor Torus.Pencil.Fuse.Arbor

structure Two (z:ℕ→ℤ) (i l k u r:T):Prop where
  D:Lane z i k r
  G:Lane z i u r
  J:Cell z l
  li:l≠i
  uk:u≠k
  eq:base z i u≡base z i k [ZMOD (3:ℤ)^4]
  still:∀y<3^4,z (put l y)≡base z i k [ZMOD (3:ℤ)^4]
  low:∀y<3^4,load 5 4 r z (put l y)≤27

theorem Two.equal (E:Two z i l k u r) (v:T) (e:v=k ∨ v=u) (hx:x<3^3):
    z (pt3 i v x)≡base z i k [ZMOD (3:ℤ)^5]:=by
  rcases e with rfl|rfl
  · exact E.D.fixed hx
  exact (E.G.fixed hx).trans (E.D.sameSixth E.G E.uk E.eq).symm

theorem Two.different (E:Two z i l k u r):
    ∃y<3^4,¬z (put l y)≡base z i k [ZMOD (3:ℤ)^5]:=by
  by_contra! h
  have B:Prefix 3 4 2 (trim 4 z l):=by
    intro x hx y hy
    have H:=(h x hx).trans (h y hy).symm
    rw [Int.modEq_iff_dvd,E.J.diff hx hy,show (3:ℤ)^5=3^3*3^2 by decide] at H
    exact (mul_dvd_mul_iff_left (by decide:(3:ℤ)^3≠0)).mp H
  obtain ⟨x,hx,L⟩:=E.J.first.half (by decide:0<3) B
    (by rw [show 3+1=4 by decide,Fuse.Wing.tenth];decide) E.D.nr
  have C:=E.low x hx
  rw [E.J.flow hx 2] at C
  norm_num at L
  omega

theorem reverseMatch {a b c d:ℤ} {s:ZMod 3}
    (P:matchAt 3 4 0 s (a-b) (c-d)):matchAt 3 4 0 s (b-a) (d-c):=by
  rw [matchAt] at P ⊢
  rw [←neg_sub a b,←neg_sub c d,mul_neg]
  exact P.neg

theorem Two.hit (E:Two z i l k u r) (hy:y<3^4)
    (F:¬z (put l y)≡base z i k [ZMOD (3:ℤ)^5]) :
    ∃s:T,s≠0 ∧ s≠r ∧ ∀v:T,v=k ∨ v=u → ∀x<3^3,
      matchAt 3 4 0 s ((put l y:ℤ)-pt3 i v x) (z (put l y)-z (pt3 i v x)):=by
  obtain ⟨s,N,M⟩:=nextMatch E.li.symm (E.still y hy) F
  refine ⟨s,N,?_,fun v e x hx=>reverseMatch (M _ _ _ _ (Int.ModEq.refl _) (E.equal v e hx))⟩
  rintro rfl
  have L:=E.low y hy
  rw [load_step E.J.lip] at L
  have A:2*3^3≤cross 4 4 s z l y:=
    pairCross E.li.symm E.uk 4 3 (fun v e x hx=>M _ _ _ _ (Int.ModEq.refl _) (E.equal v e hx))
  norm_num at A
  omega

#print axioms Two.different
#print axioms Two.hit

end Fifth

end Torus.Pencil.Trio.Reach
