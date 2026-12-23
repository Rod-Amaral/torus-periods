import TorusFiveArborNoNine
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

open Torus.Pencil.Trio.Deeper
variable {n:ℕ}

def bonus (k:ℕ):List Vec :=
   match k with
   | 1776 | 1777 => threeOrders 0 111
   | 1786 => threeOrders 0 111 ++ sixOrders 0 1 11 ++ [(1,1,1)]
   | 1795 => threeOrders 0 113 ++ threeOrders 1 2
   | 1798 => threeOrders 0 112 ++ sixOrders 0 1 12
   | 1958 => threeOrders 0 122
   | 3558 => threeOrders 0 222
   | _ => []

set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 8192

theorem accessible : ∀a b c:Type6,∀x y:Fin 4,
    let g:=key a b c
    bonus (pointCode g x y)≠[] → g∈[0,1,4,22,44,55,111,112,122,222,233]:=by decide +kernel

theorem changeBonus {R S:K→ℕ} (H:Refines R S) (X:x≤3) (Y:y≤3)
    (Q:bonus (pointCode (classOf R) x y)≠[]):classOf R∈changes (classOf S):=by
  let T (j:K):Type6:=⟨R j,Nat.lt_succ_iff.mpr (H j).1⟩
  have P:=accessible (T 0) (T 1) (T 2) ⟨x,by omega⟩ ⟨y,by omega⟩ Q
  obtain ⟨v,V⟩:=(H 0).2.2
  obtain ⟨w,W⟩:=(H 1).2.2
  obtain ⟨u,U⟩:=(H 2).2.2
  unfold classOf
  rw [←V,←W,←U]
  exact lifts (T 0) (T 1) (T 2) v w u P



def bonusRows (a:Letter):Prop:=∀b c:Letter,∀g∈changes (key (kind a) (kind b) (kind c)),
  ∀x y:Fin 4,bonus (pointCode g x y)≠[] → ∀r s t:K,let M:=picture a b c r s t
    space M x y → encode (childKey M x y)∈bonus (pointCode g x y)
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 8192
instance (a:Letter):Decidable (bonusRows a):=by unfold bonusRows;infer_instance

theorem allBonus : ∀a:Letter,bonusRows a:=by decide +kernel

theorem bonusRule {R S:K→ℕ} (H:Cells M S) (L:Refines R S)
    (X:x≤3) (Y:y≤3) (V:space M x y):
    bonus (pointCode (classOf R) x y)≠[] →
      encode (childKey M x y)∈bonus (pointCode (classOf R) x y):=by
  intro Q
  obtain ⟨a,b,c,A,B,C,rfl⟩:=H.names
  obtain ⟨r,s,t,rfl⟩:=as_picture A B C
  have P:=changeBonus L X Y Q
  exact allBonus a b c _ P ⟨_,Nat.lt_succ_iff.mpr X⟩ ⟨_,Nat.lt_succ_iff.mpr Y⟩ Q r s t V




#print axioms bonusRule

end Torus.Pencil.Fuse.Arbor
