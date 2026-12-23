import TorusFiveArborSixthBudget
namespace Torus.Pencil.Trio.Reach
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

open Torus.Pencil.Trio.Gain
variable {h m:ZMod 3} {p q:ℤ} {W:ℕ→ℤ}

namespace Sixth
open Torus.Pencil.Arbor Torus.Pencil.Fuse.Arbor

open Fifth

theorem Sheet.full (D:Sheet z p i r) (k m:T) (N:s≠0):
    ∃x<3^2,cross 4 5 s z i (pt3 k m x)=0:=by
  have E:Feasible 3 (1+1) (heightIndex 3 (1+1)) (nine z i k m):=by
    rw [show 1+1=2 by decide,two_cost]
    exact D.minimum9 k m
  obtain ⟨x,hx,L⟩:=minimum_fill (by decide:0<1) E N
  refine ⟨x,hx,?_⟩
  have G:=load_any (d:=0+5) D.H.free (put_lt i (put_lt k (put_lt m hx))) N
  change load 5 (0+5) s z (put i (pt3 k m x))≤3^4 at G
  rw [D.flow5 k m hx 0,L] at G
  norm_num at G
  omega

theorem Sheet.extra (D:Sheet z p i r) (li:l≠i) (hy:y<3^4)
    (E:z (put i (pt3 k m 0))≡z (put l y) [ZMOD (3:ℤ)^5])
    (hx:x<3^2):
    z (put i (pt3 k m x))≡z (put l y) [ZMOD (3:ℤ)^6]:=by
  apply (D.even k m hx).trans
  by_contra v
  obtain ⟨s,N,V⟩:=nextMatch li E v
  obtain ⟨u,hu,U⟩:=D.full k m N
  exact no_match li hy U (V _ _ _ _ (D.even k m hu) (Int.ModEq.refl _))

theorem Sheet.matches (D:Sheet z p i r) (G:Sheet z p l r) (li:l≠i)
    (X:4≤total (labels z p i r) c):
    ∃y<3^4,∀k m:T,labels z p i r k m=c → ∀x<3^2,
      z (put i (pt3 k m x))≡z (put l y) [ZMOD (3:ℤ)^6]:=by
  have F:c+r*(i-l)≠c:=fun e=>mul_ne_zero D.nr (sub_ne_zero.mpr li.symm)
    (add_left_cancel (e.trans (add_zero _).symm))
  obtain ⟨v,V⟩:=elsewhere G D li X F
  have P:0<3^2:=by decide
  have Y:=put_lt (0:T) (put_lt v P)
  refine ⟨pt3 0 v 0,Y,?_⟩
  intro k m M x hx
  apply D.extra li Y _ hx
  have L:=D.same4 _ (put_lt k (put_lt m P))
  have J:=G.same4 _ Y
  have B:mark z p 4 0 i (pt3 k m 0)=mark z p 4 0 l (pt3 0 v 0):=by
    unfold labels mark at V M
    unfold mark
    linear_combination M-V
  have A:=(mark_iff L J).mp B
  simpa only [matchAt,ZMod.val_zero,Nat.cast_zero,mul_zero,zero_mul,Int.modEq_zero_iff_dvd,
    show 0+1+4=5 by decide,Nat.cast_ofNat,Int.modEq_iff_dvd,zero_sub,dvd_neg] using A

#print axioms Sheet.extra
#print axioms Sheet.matches

end Sixth

end Torus.Pencil.Trio.Reach
