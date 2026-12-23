import TorusFiveArborOrbitRayShedRigid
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

open Mirror.Spin Strips
variable {S:Finset (ZMod q)} {A B:ZMod q→ZMod q} {s:ZMod 2}


theorem Fork.shared (R:Fork F x y P i d s) (E:F.S (i,x,u)=F.S (i,x,v)):
    F.bit d i u=F.bit d i v:=by
  have B:3≤(live F y P).card:=by rw [R.high];have :=R.big;omega
  have H:=digitEq (by decide:0<2) R.lt ((ZMod.intCast_eq_intCast_iff _ _ _).mp E)
  rwa [R.agree.matching B R.lt (i,x,u) R.toSingle.mem,
    R.agree.matching B R.lt (i,x,v) R.toSingle.mem] at H

theorem Fork.compact (R:Fork F x y P i d s) (L:(pool F x P).card≤2)
    (U:F.bit d i u≠F.bit d i w) (V:F.bit d i v≠F.bit d i w):
    F.S (i,x,u)=F.S (i,x,v):=by
  have I:F.S (i,x,u)∈(pool F x P).erase (F.S (i,x,w)):=
    mem_erase.mpr ⟨fun e=>U (R.shared e),R.toSingle.protected u⟩
  have J:F.S (i,x,v)∈(pool F x P).erase (F.S (i,x,w)):=
    mem_erase.mpr ⟨fun e=>V (R.shared e),R.toSingle.protected v⟩
  have K:=card_erase_of_mem (R.toSingle.protected w)
  exact card_le_one.mp (by omega:((pool F x P).erase (F.S (i,x,w))).card≤1) _ I _ J

theorem Fork.both (R:Fork F x y P i d s) (L:(pool F x P).card≤2):
    (∃r,∀u∈splitOff F i d s,F.S (i,x,u)=r) ∧ (∃r,∀u∈leftOver F i d s,F.S (i,x,u)=r):=by
  obtain ⟨u,U⟩:=R.turns
  obtain ⟨v,V⟩:=R.toSingle.other_side
  have W:=R.moved v V
  constructor
  · refine ⟨F.S (i,x,u),fun w J=>R.compact L (w:=v) ?_ ?_⟩
    · rw [W];exact (mem_filter.mp J).2
    rw [W];exact U
  refine ⟨F.S (i,x,v),fun t J=>R.compact L (w:=u) ?_ ?_⟩
  · rw [(mem_filter.mp J).2];exact U.symm
  rw [W];exact U.symm

end
end Torus.Duplex.Ridge.Peel
