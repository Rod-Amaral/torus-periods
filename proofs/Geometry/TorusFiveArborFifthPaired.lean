import TorusFiveArborFifthRemote
namespace Torus.Pencil.Trio.Reach
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

open Torus.Pencil.Trio.Gain
variable {h m:ZMod 3} {p q:ℤ} {W:ℕ→ℤ}

namespace Fifth
open Torus.Pencil.Arbor Torus.Pencil.Fuse.Arbor

def FifthPair (z:ℕ→ℤ) (i:T) (p:ℤ):Prop:=
  ∃j t:T,t≠j ∧ z (pt3 i j 0)≡p [ZMOD (3:ℤ)^4] ∧
    ∀v:T,v=j ∨ v=t → ∀x<3^4,z (pt3 i v x)≡z (pt3 i j 0) [ZMOD (3:ℤ)^5]

def Paired (z:ℕ→ℤ):Prop:=
  ∃i l:T,l≠i ∧ ∃p:ℤ,FifthPair z i p ∧ FifthPair z l p

theorem allSame (H:Feasible 3 6 14 z) (flat:¬Active (root 3 z))
    (V:Varies z i) (li:l≠i) (U:Varies z l)
    (A:RowPair 4 z i p) (R:RowPair 4 z l p):FifthPair z i p:=by
  obtain ⟨j,t,tj,P⟩:=A
  have B:=H.restrict i
  have cell (v:T):Cell (child z i) v:=
    ⟨⟨B.lip,no_second B.lip B.free V v,entryQuiet (a:=3) (n:=11) H flat V li U v⟩,B⟩
  have J:=P j (.inl rfl)
  have K:=P t (.inr rfl)
  have Z:0<3^4:=by decide
  have L:¬Active (root 3 (trim 4 (child z i) j)):=by
    have old:=R
    obtain ⟨m,_,_,Q⟩:=old
    rcases oneStill H (cell j) (cell t) tj li J (K 0 Z) (Q m (.inl rfl)) with X|Y
    · exact X
    exact noActive H (cell j) (cell t) li R tj J (K 0 Z) Y
  have M:=noActive H (cell t) (cell j) li R tj.symm K (J 0 Z) L
  have E:=dropOne (d:=3) (i:=i) (x:=put j 0) (y:=put t 0) H ((J 0 Z).trans (K 0 Z).symm)
  obtain ⟨k,u,N,W⟩:=(cell t).first.duplicate (by decide)
  have X:=(cell j).repeat (cell t) tj E L N W
  have Y:=(cell t).still M (put_lt k (by decide:0<3^3))
  refine ⟨j,t,tj,J 0 Z,?_⟩
  rintro v (rfl|rfl) x hx
  · exact raiseFive H ((cell v).still L hx)
  exact raiseFive H ((((cell v).still M hx).trans Y.symm).trans X.symm)

theorem pairs (H:Feasible 3 6 14 z) (P:FourVary z):Paired z:=by
  obtain ⟨flat,i,l,N,V,U,p,A,R⟩:=P
  exact ⟨i,l,N,p,allSame H flat V N U A R,allSame H flat U N.symm V R A⟩

/-- All 324 selected outputs agree through four digits. Each group of 162
    agrees through a fifth digit, which might depend on the row. -/
theorem paired729 (H:Feasible 3 6 14 z):
    TwoBranches 5 z ∨ EightCells 4 z ∨ Paired z:=by
  rcases live729 H with K|K|K
  · exact .inl K
  · exact .inr (.inl K)
  exact .inr (.inr (pairs H K))

#print axioms allSame
#print axioms paired729

end Fifth

end Torus.Pencil.Trio.Reach
