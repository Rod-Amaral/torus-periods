import TorusFiveArborReport
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

def extraDeck (k:ℕ):List Vec :=
   match k with
   | 0 => [(0,0,0)]
   | 16 | 17 => threeOrders 0 1
   | 192 => threeOrders 0 12
   | 352 | 353 => threeOrders 0 22
   | 1792 | 1793 => threeOrders 0 112
   | _ => []

set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 8192
theorem furtherLift : ∀a b c:Type6,∀v w u:Bool,
    let g:=key a b c
    let j:=key (pick a v) (pick b w) (pick c u)
    g∈[0,1,12,22,112] → g∈changes j:=by decide +kernel

theorem furtherReach : ∀a b c:Type6,∀x y:Fin 4,
    let g:=key a b c
    extraDeck (pointCode g x y)≠[] → g∈[0,1,12,22,112]:=by decide +kernel

theorem changeMore {R S:K→ℕ} (H:Refines R S) (X:x≤3) (Y:y≤3)
    (Q:extraDeck (pointCode (classOf R) x y)≠[]):classOf R∈changes (classOf S):=by
  let T (j:K):Type6:=⟨R j,Nat.lt_succ_iff.mpr (H j).1⟩
  have P:=furtherReach (T 0) (T 1) (T 2) ⟨x,by omega⟩ ⟨y,by omega⟩ Q
  obtain ⟨v,V⟩:=(H 0).2.2
  obtain ⟨w,W⟩:=(H 1).2.2
  obtain ⟨u,U⟩:=(H 2).2.2
  unfold classOf
  rw [←V,←W,←U]
  exact furtherLift (T 0) (T 1) (T 2) v w u P


def moreRows (a:Letter):Prop:=∀b c:Letter,∀g∈changes (key (kind a) (kind b) (kind c)),
  ∀x y:Fin 4,extraDeck (pointCode g x y)≠[] → ∀r s t:K,let M:=picture a b c r s t
    space M x y → encode (childKey M x y)∈extraDeck (pointCode g x y)
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 8192
instance (a:Letter):Decidable (moreRows a):=by unfold moreRows;infer_instance

theorem allRows : ∀a:Letter,moreRows a:=by decide +kernel

theorem wideRule {R S:K→ℕ} (H:Cells M S) (L:Refines R S)
    (X:x≤3) (Y:y≤3) (V:space M x y):
    extraDeck (pointCode (classOf R) x y)≠[] →
      encode (childKey M x y)∈extraDeck (pointCode (classOf R) x y):=by
  intro Q
  obtain ⟨a,b,c,A,B,C,rfl⟩:=H.names
  obtain ⟨r,s,t,rfl⟩:=as_picture A B C
  have P:=changeMore L X Y Q
  exact allRows a b c _ P ⟨_,Nat.lt_succ_iff.mpr X⟩ ⟨_,Nat.lt_succ_iff.mpr Y⟩ Q r s t V


#print axioms wideRule

end Torus.Pencil.Fuse.Arbor
