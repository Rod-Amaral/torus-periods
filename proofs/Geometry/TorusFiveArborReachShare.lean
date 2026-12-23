import TorusFiveArborReachLate
namespace Torus.Pencil.Trio.Reach
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

open Torus.Pencil.Trio.Gain
variable {h m:ZMod 3} {p q:ℤ} {W:ℕ→ℤ}

abbrev pt3 (i j:T) (x:ℕ):=put i (put j x)
abbrev base (z:ℕ→ℤ) (i j:T):=z (pt3 i j 0)

theorem Deep.stable (D:Deep z i) (k:T) (hx:x<3^3):
    z (pt3 i k x)≡base z i k [ZMOD (3:ℤ)^6]:=by
  rw [pt3,base,pt3,Int.modEq_iff_dvd,D.diff (put_lt k hx) (put_lt k (by decide:0<3^3)),
    (D.deeper k).diff hx (by decide),←mul_assoc,←pow_add]
  exact dvd_mul_right _ _

theorem Deep.full (D:Deep z i) (k:T) (N:s≠0):
    ∃x<3^3,cross 4 4 s z i (put k x)=0:=by
  have E:Feasible 3 (2+1) (heightIndex 3 (2+1)) (inside z i k):=by
    rw [show 2+1=3 by decide,three_cost]
    exact D.inner k
  obtain ⟨x,hx,L⟩:=minimum_fill (by decide:0<2) E N
  refine ⟨x,hx,?_⟩
  have G:=load_any (d:=0+4) D.H.free (put_lt i (put_lt k hx)) N
  rw [D.count k hx 0,L] at G
  norm_num at G
  omega

theorem nextMatch (li:l≠i) (E:p≡q [ZMOD (3:ℤ)^d]) (F:¬p≡q [ZMOD (3:ℤ)^(d+1)]):
    ∃s:T,s≠0 ∧ ∀x y:ℕ,∀p' q':ℤ,p'≡p [ZMOD (3:ℤ)^(d+1)] →
       q'≡q [ZMOD (3:ℤ)^(d+1)] → matchAt 3 d 0 s ((put l y:ℤ)-put i x) (q'-p'):=by
  obtain ⟨m,M⟩:=Int.modEq_iff_dvd.mp E
  have N:(m:T)≠0:=by
    intro zz
    apply F
    rw [Int.modEq_iff_dvd,M,pow_succ]
    exact mul_dvd_mul_left _ ((ZMod.intCast_zmod_eq_zero_iff_dvd m 3).mp zz)
  let s:=(m:T)/(l-i)
  refine ⟨s,div_ne_zero N (sub_ne_zero.mpr li),?_⟩
  intro x y p' q' A B
  rw [matchAt,show 0+1+d=d+1 by omega,mul_assoc]
  apply (B.sub A).trans
  rw [M,pow_succ]
  apply Int.ModEq.mul_left'
  rw [show (3:ℤ)=↑(3:ℕ) from rfl,←ZMod.intCast_eq_intCast_iff _ _ 3]
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,ZMod.natCast_zmod_val]
  exact (div_mul_cancel₀ _ (sub_ne_zero.mpr li)).symm

theorem Deep.extra (D:Deep z i) (li:l≠i)
    (E:base z i k≡base z l t [ZMOD (3:ℤ)^4]):
    base z i k≡base z l t [ZMOD (3:ℤ)^5]:=by
  by_contra v
  obtain ⟨s,N,V⟩:=nextMatch li E v
  obtain ⟨x,hx,U⟩:=D.full k N
  exact no_match li (put_lt t (by decide:0<3^3)) U
    (V (put k x) (put t 0) _ _ ((D.stable k hx).of_dvd
      (pow_dvd_pow _ (by decide:4+1≤6))) (Int.ModEq.refl _))

theorem Deep.noTwin (D:Deep z i) (G:Deep z l) (li:l≠i) (uk:u≠k)
    (E:base z i k≡base z l t [ZMOD (3:ℤ)^4])
    (F:base z i u≡base z l t [ZMOD (3:ℤ)^4]):False:=by
  obtain ⟨x,hx,R⟩:=D.budget k
  have X:=D.stable k hx
  have Y:=(D.extra li E).trans (D.extra li F).symm
  have L:=lateCell (z:=z) (x:=put k x) (k:=t) (d:=4) li (fun y hy=>
    (((D.stable k hx).of_dvd (pow_dvd_pow _ (by decide:4≤6))).trans E).trans
      ((G.stable t hy).symm.of_dvd (pow_dvd_pow _ (by decide:4≤6))))
  have K:27≤late 3 2 (trim 4 z i) k x:=by
    apply lateRow uk
    intro y hy
    have B:z (pt3 i k x)≡z (pt3 i u y) [ZMOD (3:ℤ)^5]:=
      ((X.of_dvd (pow_dvd_pow _ (by decide:5≤6))).trans Y).trans
        ((D.stable u hy).symm.of_dvd (pow_dvd_pow _ (by decide:5≤6)))
    rw [Int.modEq_iff_dvd,pt3,pt3,D.diff (put_lt k hx) (put_lt u hy),
      show (3:ℤ)^5=3^3*3^2 by decide] at B
    exact Int.modEq_iff_dvd.mpr ((mul_dvd_mul_iff_left (by decide:(3:ℤ)^3≠0)).mp B)
  omega

#print axioms Deep.noTwin

end Torus.Pencil.Trio.Reach
