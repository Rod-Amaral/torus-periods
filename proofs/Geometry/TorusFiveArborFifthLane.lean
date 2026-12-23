import TorusFiveArborReachFive
namespace Torus.Pencil.Trio.Reach
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

open Torus.Pencil.Trio.Gain
variable {h m:ZMod 3} {p q:ℤ} {W:ℕ→ℤ}

namespace Fifth
open Torus.Pencil.Arbor Torus.Pencil.Fuse.Arbor

abbrev reduced (W:ℕ→ℤ) (k:T):=Torus.Tree.cut 3 3 (child W k)
abbrev panel (z:ℕ→ℤ) (i k:T):=reduced (trim 4 z i) k

structure Lane (z:ℕ→ℤ) (i k r:T) : Prop extends Cell z i where
  nr:r≠0
  live:Active (root 3 (trim 4 z i))
  hold:∀x<3^3,load 5 4 r z (pt3 i k x)≤27

theorem Lane.quiet (D:Lane z i k r):Quiet 3 3 (child (trim 4 z i) k):=
  no_second D.first.lip D.first.free D.live k

theorem Lane.good (D:Lane z i k r):Feasible 3 3 8 (panel z i k):=
  (D.first.restrict k).cut D.quiet

theorem Lane.wdiff (D:Lane z i k r) (hx:x<3^3) (hy:y<3^3):
    trim 4 z i (put k y)-trim 4 z i (put k x)=(3:ℤ)^2*(panel z i k y-panel z i k x):=by
  rw [dy D.first.lip,cut_diff (Lip.sub D.first.lip k) D.quiet hx hy]
  unfold panel reduced
  ring

theorem Lane.fixed (D:Lane z i k r) (hx:x<3^3):
    z (pt3 i k x)≡base z i k [ZMOD (3:ℤ)^5]:=by
  rw [base,pt3,pt3,Int.modEq_iff_dvd,D.diff (put_lt k hx) (put_lt k (by decide:0<3^3)),
    D.wdiff hx (by decide),←mul_assoc,←pow_add]
  exact dvd_mul_right _ _

theorem Lane.flow4 (D:Lane z i k r) (hx:x<3^3) (s:T):
    load 5 4 s z (pt3 i k x)=cross 4 4 s z i (put k x)+
      3*cross 3 2 s (trim 4 z i) k x+9*load 3 1 s (panel z i k) x:=by
  rw [pt3,D.flow (put_lt k hx) 2,load_step D.first.lip,
    shift_load (Lip.sub D.first.lip k) D.quiet 1 s hx]
  unfold panel reduced
  ring

theorem Lane.low (D:Lane z i k r) (hx:x<3^3):
    load 3 1 r (panel z i k) x≤3:=by
  have B:=D.hold _ hx
  rw [D.flow4 hx] at B
  omega

theorem Lane.varies (D:Lane z i k r):Active (root 3 (panel z i k)):=by
  by_contra v
  obtain ⟨x,hx,L⟩:=D.good.half (by decide:0<2) (fixed_low D.good.lip v 2)
    (by rw [show 2+1=3 by decide,three_cost]) D.nr
  have B:=D.low hx
  norm_num at L
  omega

theorem Lane.deeper (D:Lane z i k r) (m:T):TwoCuts 2 (panel z i k) m:=by
  have Q:=no_second D.good.lip D.good.free D.varies m
  refine ⟨D.good.lip,Q,quiet_level (D.good.restrict m) Q D.nr ?_⟩
  intro x hx
  have U:=D.low (put_lt m hx)
  rw [load_step D.good.lip] at U
  norm_num
  omega

#print axioms Lane.deeper
end Fifth

end Torus.Pencil.Trio.Reach
