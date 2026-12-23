import TorusFiveArborFifthCharge
namespace Torus.Pencil.Trio.Reach
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

open Torus.Pencil.Trio.Gain
variable {h m:ZMod 3} {p q:ℤ} {W:ℕ→ℤ}

namespace Fifth
open Torus.Pencil.Arbor Torus.Pencil.Fuse.Arbor

theorem Two.big (E:Two z i l k u r):54≤early z i l k:=by
  obtain ⟨m,t,N,P⟩:=E.D.good.duplicate (by decide)
  have L:∀s:T,s≠0 → ∃x<3^2,cross 2 1 s (panel z i k) m x<3^2:=by
    intro s S
    refine ⟨0,by decide,?_⟩
    have B:=E.thin S (put_lt m (by decide:0<3^2))
    rw [load_step E.D.good.lip] at B
    norm_num
    omega
  obtain ⟨x,hx,U⟩:=E.D.budget m
  have B:=lateNine (z:=panel z i k) (x:=x) N (fun _ hy=>tied E.D.good.lip N P
    (E.D.deeper m).Q (E.D.deeper t).Q L hx hy)
  have A:=E.tally (put_lt m hx)
  unfold pt3 at U
  omega

theorem Two.small (E:Two z i l k u r) (S:s≠0) (hx:x<3^3):
    cross 3 2 s (trim 4 z i) u x≤9:=by
  by_cases B:s=r
  · subst s
    have U:=E.G.hold x hx
    rw [E.G.flow4 hx] at U
    omega
  have A:=E.charge S B (.inr rfl) hx
  have L:=load_any (d:=4) E.D.H.free (put_lt i (put_lt u hx)) S
  change load 5 4 s z (pt3 i u x)≤3^4 at L
  rw [E.G.flow4 hx] at L
  have:=E.big
  norm_num at L
  omega

theorem Lane.group (D:Lane z i k r) (m t:T) (hx:x<3^2) (hy:y<3^2):
    trim 4 z i (pt3 k m x)≡trim 4 z i (pt3 k t y) [ZMOD (3:ℤ)^3] ↔
      root 3 (panel z i k) m=root 3 (panel z i k) t:=by
  rw [pt3,pt3,Int.modEq_iff_dvd,D.wdiff (put_lt m hx) (put_lt t hy),pow_succ _ 2,
    Int.mul_dvd_mul_iff_left (by decide:(3:ℤ)^2≠0),←Int.modEq_iff_dvd,
    show (3:ℤ)=↑(3:ℕ) from rfl,←ZMod.intCast_eq_intCast_iff _ _ 3,
    residue D.good.lip,residue D.good.lip]

theorem Two.align (E:Two z i l k u r) (m t:T) (hx:x<3^2) (hy:y<3^2):
    trim 4 z i (pt3 u t x)≡trim 4 z i (pt3 k m y) [ZMOD (3:ℤ)^2]:=by
  have A:=E.equal u (.inr rfl) (put_lt t hx)
  have C:=A.trans (E.D.fixed (put_lt m hy)).symm
  rw [pt3,pt3,Int.modEq_iff_dvd,E.D.diff (put_lt u (put_lt t hx)) (put_lt k (put_lt m hy)),
      show (3:ℤ)^5=3^3*3^2 by decide] at C
  exact Int.modEq_iff_dvd.mpr ((mul_dvd_mul_iff_left (by decide:(3:ℤ)^3≠0)).mp C)

#print axioms Two.small
#print axioms Two.align

end Fifth

end Torus.Pencil.Trio.Reach
