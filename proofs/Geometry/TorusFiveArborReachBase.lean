import TorusFiveArborGainUniform
namespace Torus.Pencil.Trio.Reach
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

open Torus.Pencil.Trio.Gain
variable {h m:ZMod 3} {p q:ℤ} {W:ℕ→ℤ}

abbrev trim (n:ℕ) (Z:ℕ→ℤ) (i:T):ℕ→ℤ:=
  Torus.Tree.cut 3 n (Torus.Tree.cut 3 n (child Z i))

structure TwoCuts (n:ℕ) (z:ℕ→ℤ) (i:T):Prop where
  lip:Lip 3 z
  Q:Quiet 3 n (child z i)
  R:Quiet 3 n (Torus.Tree.cut 3 n (child z i))

theorem TwoCuts.diff (D:TwoCuts n z i) (hx:x<3^n) (hy:y<3^n):
    z (put i y)-z (put i x)=(3:ℤ)^3*(trim n z i y-trim n z i x):=by
  rw [dy D.lip,cut_diff (Lip.sub D.lip i) D.Q hx hy,
    cut_diff (cut_lip (Lip.sub D.lip i) D.Q) D.R hx hy]
  unfold trim
  ring

theorem TwoCuts.flow (D:TwoCuts n z i) (hx:x<3^n) (d:ℕ) (r:T):
    load (n+1) (d+2) r z (put i x)=cross n (d+2) r z i x+3*load n d r (trim n z i) x:=by
  rw [load_step D.lip,shift_load (Lip.sub D.lip i) D.Q (d+1) r hx,
    shift_load (cut_lip (Lip.sub D.lip i) D.Q) D.R d r hx]

structure Cell (z:ℕ→ℤ) (i:T) : Prop extends TwoCuts 4 z i where
  H:Feasible 3 5 13 z

structure Deep (z:ℕ→ℤ) (i:T) : Prop extends Cell z i where
  varies:Active (root 3 (trim 4 z i))
  deeper:∀k:T,TwoCuts 3 (trim 4 z i) k

structure LimitedAt (z:ℕ→ℤ) (i r:T) : Prop extends Cell z i where
  nr:r≠0
  limited:∀x<3^4,load 5 3 r z (put i x)≤27

abbrev inside (z:ℕ→ℤ) (i k:T):=trim 3 (trim 4 z i) k

theorem Cell.first (D:Cell z i):Feasible 3 4 10 (trim 4 z i):=
  ((D.H.restrict i).cut D.Q).cut D.R

theorem LimitedAt.low (D:LimitedAt z i r) (hx:x<3^4):
    load 4 1 r (trim 4 z i) x≤9:=by
  have P:=D.limited x hx
  rw [D.flow hx 1] at P
  omega

theorem LimitedAt.varies (D:LimitedAt z i r):Active (root 3 (trim 4 z i)):=by
  by_contra v
  have E:=fixed_low D.first.lip v 3
  obtain ⟨x,hx,L⟩:=D.first.half (by decide:0<3) E
    (by rw [show 3+1=4 by decide,Fuse.Wing.tenth];decide) D.nr
  have G:=D.low hx
  norm_num at L
  omega

theorem LimitedAt.deeper (D:LimitedAt z i r) (k:T):TwoCuts 3 (trim 4 z i) k:=by
  have Q:=no_second D.first.lip D.first.free D.varies k
  refine ⟨D.first.lip,Q,quiet_level (D.first.restrict k) Q D.nr ?_⟩
  intro x hx
  have U:=D.low (put_lt k hx)
  rw [load_step D.first.lip] at U
  norm_num
  omega

theorem LimitedAt.deep (D:LimitedAt z i r):Deep z i:=
  ⟨D.toCell,D.varies,D.deeper⟩

theorem Deep.inner (D:Deep z i) (k:T):
    Feasible 3 3 7 (inside z i k):=
  ((D.first.restrict k).cut (D.deeper k).Q).cut (D.deeper k).R

theorem Deep.count (D:Deep z i) (k:T) (hx:x<3^3) (d:ℕ) (s:T):
    load 5 (d+4) s z (put i (put k x))=cross 4 (d+4) s z i (put k x)+
      3*cross 3 (d+2) s (trim 4 z i) k x+9*load 3 d s (inside z i k) x:=by
  rw [D.flow (put_lt k hx) (d+2),(D.deeper k).flow hx d]
  unfold inside
  ring

#print axioms Deep.inner
#print axioms Deep.count

end Torus.Pencil.Trio.Reach
