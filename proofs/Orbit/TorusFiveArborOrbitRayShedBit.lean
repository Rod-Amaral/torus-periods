import TorusFiveArborOrbitRayShedSlot
namespace Torus.Duplex.Ridge.Peel
open Weighted
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]


theorem Single.tie (S:Single F x y P i) (H:F.Sync (live F y P) d) (lt:d<a)
    (J:j∈live F y P) (ne:i≠j) (N:tail F x i u≠tail F y i 0) :
    ∀w,F.bit d i u=F.bit d j w:=by
  have B:3≤(live F y P).card:=by rw [S.high];have :=S.big;omega
  have odd:2<q:=by have :=S.big;omega
  let s:=y-F.bit d j u
  let I:Fin t→ZMod q→ZMod 2:=fun k v=>s+F.bit d k v
  have A:Sheet F I (live F y P):=H.sheet B lt s
  have Y:I j u=y:=sub_add_cancel _ _
  have here (z:ZMod 2):F.Here i z b P.val:=by
    rcases (by decide:∀x y z:ZMod 2,x≠y→z=x ∨ z=y) x y z S.xy with rfl|rfl
    · exact S.here
    exact S.other
  have JY:∀w,I j w=y:=A.fixed odd J S.mem ne.symm S.xy.symm (S.right J) (S.out ne)
    (here (I i u)) Y rfl
  have R:=A.split odd J S.mem ne.symm
  simp only [JY] at R
  have U (v):F.h (i,I i v,v) ≡ P.val [ZMOD (q^b:ℕ)]:=here (I i v) v
  have L:=R.calm (S.right J) U (S.calm J)
  obtain ⟨v,V⟩:=S.anchor
  have W:tail F (I i v) i v=tail F y i 0:=by
    rcases (by decide:∀x y z:ZMod 2,x≠y→z=x ∨ z=y) x y (I i v) S.xy with e|e
    · rw [e];exact V
    rw [e];exact S.calm S.mem _ _
  have K:I i u=y:=by
    apply Or.resolve_left ((by decide:∀x y z:ZMod 2,x≠y→z=x ∨ z=y) x y (I i u) S.xy)
    intro e
    have Q:tail F (I i u) i u=tail F y i 0:=(L u v).trans W
    rw [e] at Q
    exact N Q
  intro w
  exact add_left_cancel (show s+F.bit d i u=s+F.bit d j w from K.trans (JY w).symm)

end
end Torus.Duplex.Ridge.Peel
