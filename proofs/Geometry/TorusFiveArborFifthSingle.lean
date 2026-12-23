import TorusFiveArborFifthImpossible
namespace Torus.Pencil.Trio.Reach
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

open Torus.Pencil.Trio.Gain
variable {h m:ZMod 3} {p q:ℤ} {W:ℕ→ℤ}

namespace Fifth
open Torus.Pencil.Arbor Torus.Pencil.Fuse.Arbor

theorem single (D:Cell z i) (li:l≠i) (V:Active (root 3 (trim 4 z i)))
    (E:base z i m≡z (put l 0) [ZMOD (3:ℤ)^3])
    (W:¬base z i m≡z (put l 0) [ZMOD (3:ℤ)^4]):TwoCuts 3 (trim 4 z i) m:=by
  obtain ⟨r,N,M⟩:=nextMatch li E W
  have Q:=no_second D.first.lip D.first.free V m
  refine ⟨D.first.lip,Q,quiet_level (D.first.restrict m) Q N ?_⟩
  intro x hx
  have P:cross 4 3 r z i (put m x)≠0:=by
    intro h
    exact no_match li (by decide:0<3^4) h (M _ _ _ _ (D.block m hx) (Int.ModEq.refl _))
  have L:=load_any (d:=3) D.H.free (put_lt i (put_lt m hx)) N
  rw [D.flow (put_lt m hx) 1,load_step D.first.lip] at L
  norm_num at L ⊢
  omega

theorem singleFull (H:Feasible 3 6 14 z) (D:Cell (child z i) j)
    (Q:TwoCuts 3 (trim 4 (child z i) j) m) (N:s≠0):
    ∃x<3^3,cross 5 4 s z i (pt3 j m x)=0:=by
  have E:Feasible 3 (2+1) (heightIndex 3 (2+1)) (inside (child z i) j m):=by
    rw [show 2+1=3 by decide,three_cost]
    exact ((D.first.restrict m).cut Q.Q).cut Q.R
  obtain ⟨x,hx,L⟩:=minimum_fill (by decide:0<2) E N
  refine ⟨x,hx,?_⟩
  have G:=load_any (d:=4) H.free (put_lt i (put_lt j (put_lt m hx))) N
  unfold inside at L
  rw [load_step H.lip,D.flow (put_lt m hx) 2,Q.flow hx 0,L] at G
  unfold pt3
  norm_num at G
  omega

theorem singleShare (H:Feasible 3 6 14 z) (D:Cell (child z i) j)
    (Q:TwoCuts 3 (trim 4 (child z i) j) m) (li:l≠i) (hy:y<3^5)
    (E:z (put i (pt3 j m 0))≡z (put l y) [ZMOD (3:ℤ)^4]):
    z (put i (pt3 j m 0))≡z (put l y) [ZMOD (3:ℤ)^5]:=by
  by_contra v
  obtain ⟨s,N,M⟩:=nextMatch li E v
  obtain ⟨x,hx,U⟩:=singleFull H D Q N
  exact no_match li hy U (M _ _ _ _ (raiseFive H (D.block m hx)) (Int.ModEq.refl _))

#print axioms singleShare

end Fifth

end Torus.Pencil.Trio.Reach
