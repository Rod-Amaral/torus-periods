import TorusFiveArborSixthMajority
namespace Torus.Pencil.Trio.Reach
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

open Torus.Pencil.Trio.Gain
variable {h m:ZMod 3} {p q:ℤ} {W:ℕ→ℤ}

namespace Sixth
open Torus.Pencil.Arbor Torus.Pencil.Fuse.Arbor

abbrev nine (z:ℕ→ℤ) (i k m:T):=Torus.Tree.cut 3 2 (trim 2 (child (trim 4 z i) k) m)

theorem Slice.two (D:Slice z r) (k m:T):TwoCuts 2 (child z k) m:=by
  obtain ⟨l,lk⟩:∃l:T,l≠k:=(by decide:∀k:T,∃l:T,l≠k) k
  have P:=D.H.restrict k
  exact ⟨P.lip,no_second P.lip P.free (D.active k) m,
    entryQuiet (a:=1) (n:=7) D.H D.flat (D.active k) lk (D.active l) m⟩

theorem Slice.after (D:Slice z r) (k m:T):Feasible 3 2 6 (trim 2 (child z k) m):=
  (((D.H.restrict k).restrict m).cut (D.two k m).Q).cut (D.two k m).R

theorem Slice.third (D:Slice z r) (k m:T):Quiet 3 2 (trim 2 (child z k) m):=by
  have G:=D.after k m
  apply spare G.lip (limited G.free) D.nr
  intro x hx
  have L:=D.limit k (put_lt m hx)
  rw [(D.two k m).flow hx 0] at L
  norm_num
  omega

theorem Sheet.minimum9 (D:Sheet z p i r) (k m:T):Feasible 3 2 5 (nine z i k m):=
  (D.slice.after k m).cut (D.slice.third k m)

theorem Sheet.even (D:Sheet z p i r) (k m:T) (hx:x<3^2):
    z (put i (pt3 k m x))≡z (put i (pt3 k m 0)) [ZMOD (3:ℤ)^6]:=by
  have Z:0<3^2:=by decide
  rw [Int.modEq_iff_dvd,pt3,pt3,D.diff (put_lt k (put_lt m hx)) (put_lt k (put_lt m Z)),
    dy D.first.lip,(D.slice.two k m).diff hx Z,Nat.cast_ofNat]
  exact ⟨3*(trim 2 (child (trim 4 z i) k) m 0-trim 2 (child (trim 4 z i) k) m x),by ring⟩

theorem Sheet.flow5 (D:Sheet z p i r) (k m:T) (hx:x<3^2) (d:ℕ) (s:T):
    load 5 (d+5) s z (put i (pt3 k m x))=cross 4 (d+5) s z i (pt3 k m x)+
      3*cross 3 (d+3) s (trim 4 z i) k (put m x)+
      9*cross 2 (d+3) s (child (trim 4 z i) k) m x+
      27*load 2 d s (nine z i k m) x:=by
  rw [pt3,D.flow (put_lt k (put_lt m hx)) (d+3),load_step D.first.lip,
    (D.slice.two k m).flow hx (d+1),
    shift_load (D.slice.after k m).lip (D.slice.third k m) d s hx]
  unfold nine
  ring

#print axioms Sheet.minimum9
#print axioms Sheet.flow5

end Sixth

end Torus.Pencil.Trio.Reach
