import TorusFiveArborFifthPaired
namespace Torus.Pencil.Trio.Reach
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

open Torus.Pencil.Trio.Gain
variable {h m:ZMod 3} {p q:ℤ} {W:ℕ→ℤ}

namespace Sixth
open Torus.Pencil.Arbor Torus.Pencil.Fuse.Arbor

structure Slice (z:ℕ→ℤ) (r:T):Prop where
  H:Feasible 3 4 10 z
  flat:¬Active (root 3 z)
  nr:r≠0
  low:∀x<3^4,load 4 2 r z x≤9

theorem Slice.limit (D:Slice z r) (i:T) (hx:x<3^3):
    load 3 2 r (child z i) x≤3:=by
  have B:=D.low _ (put_lt i hx)
  rw [load_step D.H.lip] at B
  omega

theorem Slice.changes (D:Slice z r) (i:T):¬Prefix 3 3 2 (child z i):=by
  intro P
  obtain ⟨x,hx,L⟩:=(D.H.restrict i).half (by decide:0<2) P
    (by rw [show 2+1=3 by decide,three_cost]) D.nr
  have B:=D.limit i hx
  norm_num at L
  omega

theorem Slice.noThin (D:Slice z r) (P:Prefix 3 3 1 (child z i)) (N:s≠0)
    (F:∀x<3^3,load 3 1 s (child z i) x≤3):False:=by
  have H:=D.H.restrict i
  have A:∀x<3^3,load 3 1 s (child z i) x=0:=by
    apply P.gap H.lip
    intro x hx
    have B:=F x hx
    norm_num
    omega
  have Q:=prefix_quiet H.lip P A
  have R:=quiet_level H Q N (fun _ hx=>by rw [A _ hx];decide)
  have V:=quietPrefix (cut_lip H.lip Q) R
  apply D.changes i
  intro x hx y hy
  rw [cut_diff H.lip Q hx hy,pow_succ']
  exact mul_dvd_mul_left _ (V x hx y hy)

theorem Slice.few (D:Slice z r) (P:Prefix 3 3 1 (child z i)) (N:s≠0):
    cross 3 1 s z i 0≤17:=by
  by_contra! h
  apply D.noThin P N
  intro x hx
  have A:=load_any (d:=1) D.H.free (put_lt i hx) N
  rw [load_step D.H.lip,←P.cross_eq D.H.lip (by decide:0<3^3) hx s] at A
  norm_num at A
  omega

#print axioms Slice.few

end Sixth

end Torus.Pencil.Trio.Reach
