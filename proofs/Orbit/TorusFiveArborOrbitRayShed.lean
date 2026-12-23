import TorusFiveArborOrbitRayWeighNear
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


structure Single (F:Board q a (b+1) t) (x y:ZMod 2) (P:ZMod (q^b)) (i:Fin t):Prop where
  big:17≤q
  xy:x≠y
  low:(live F x P).card=1
  high:(live F y P).card=q
  here:F.Here i x b P.val
  turn:F.Moves i x b

theorem Single.right (S:Single F x y P i) (J:j∈live F y P):F.Here j y b P.val:=
  joined (by have :=S.big;omega) (by rw [S.high];have :=S.big;omega) J

theorem Single.other (S:Single F x y P i):F.Here i y b P.val:=
  F.crossing (by have :=S.big;omega) (Nat.lt_succ_self b) S.xy S.here S.turn
    (by rw [S.high];have :=S.big;omega:3≤(live F y P).card) (fun _ J=>S.right J)

theorem Single.mem (S:Single F x y P i):i∈live F y P:=present.mpr (S.other 0)

theorem Single.out (S:Single F x y P i) (J:i≠j):F.Away j x b P.val:=by
  intro u V
  have E:=S.here.transfer V (by have :=S.big;omega)
  exact J (card_le_one.mp S.low.le i (present.mpr (S.here 0)) j (present.mpr (E 0)))

theorem Single.calm (S:Single F x y P i) (J:j∈live F y P) (u v:ZMod q):
    tail F y j u=tail F y j v:=by
  have :=S.big
  exact Classical.byContradiction (fun Z=>quiet (by omega)
    (by rw [S.high];omega) J ⟨u,v,Z⟩)

theorem Single.anchor (S:Single F x y P i):∃v,tail F x i v=tail F y i 0:=by
  by_contra! L
  have :=S.big
  refine locked (F:=F) (P:=P) (by omega) S.xy (i:=i) ?_ (by rw [S.low];omega) (by rw [S.high];omega)
  exact ⟨S.other,S.here,fun u v e=>L v (e.symm.trans (S.calm S.mem u 0)),S.turn⟩

theorem Single.other_side (S:Single F x y P i):∃u,tail F x i u≠tail F y i 0:=by
  by_contra! L
  obtain ⟨u,v,N⟩:=S.turn
  exact N ((L u).trans (L v).symm)

end
end Torus.Duplex.Ridge.Peel
