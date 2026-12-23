import TorusFiveWingFocus
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

def deck (k:ℕ):List Vec:=
   match k with
   | 0 => [(0,0,0)]
   | 18 => threeOrders 0 1
   | 19 => threeOrders 0 1
   | 21 => threeOrders 0 1
   | 79 => threeOrders 0 5
   | 353 => threeOrders 0 22
   | 354 => threeOrders 0 22 ++ threeOrders 2 0
   | 357 => threeOrders 0 22
   | 711 => threeOrders 0 44 ++ threeOrders 4 0
   | 719 => threeOrders 0 55 ++ threeOrders 4 0
   | 886 => threeOrders 0 44 ++ threeOrders 1 22 ++ threeOrders 12 0
   | 887 => threeOrders 0 44 ++ sixOrders 0 1 34 ++ sixOrders 0 2 14 ++ threeOrders 4 0 ++ threeOrders 1 22 ++ threeOrders 12 0
   | 890 => threeOrders 0 44 ++ sixOrders 0 11 22 ++ threeOrders 1 22 ++ threeOrders 12 0 ++ sixOrders 1 2 12 ++ threeOrders 2 11
   | 1779 => threeOrders 0 111 ++ [(1,1,1)]
   | 1781 => threeOrders 0 111 ++ sixOrders 0 1 11
   | 1782 => threeOrders 0 111 ++ sixOrders 0 1 11 ++ [(1,1,1)]
   | 1787 => threeOrders 0 111 ++ sixOrders 0 1 11 ++ [(1,1,1)]
   | 1792 => threeOrders 0 112
   | 1793 => threeOrders 0 112
   | 1794 => threeOrders 0 112
   | 1797 => threeOrders 0 112
   | 1952 => threeOrders 0 122
   | 1953 => threeOrders 0 122
   | 1957 => threeOrders 0 122
   | 1963 => threeOrders 0 133 ++ sixOrders 0 2 13 ++ sixOrders 0 2 12 ++ sixOrders 0 1 23
   | 3557 => threeOrders 0 222
   | 3559 => threeOrders 0 333
   | 3562 => threeOrders 0 222 ++ sixOrders 0 2 22
   | 3563 => threeOrders 0 333 ++ sixOrders 0 2 23
   | 3738 => threeOrders 0 222 ++ sixOrders 0 1 122 ++ sixOrders 0 2 22 ++ threeOrders 1 22 ++ sixOrders 0 11 112 ++ threeOrders 12 0
   | _ => []

def pointCode (k x y:ℕ):ℕ:=
   if k=0 then 0 else k*16+min x y*4+max x y

def changes (k:ℕ):List ℕ:=
   match k with
   | 44 | 45 => [k,55]
   | 222 | 223 => [k,233]
   | _ => [k]

def rowLaw (R:ℕ) (x y:ℕ) (v:Vec):Prop:=
   deck (pointCode R x y)≠[] → v∈deck (pointCode R x y)
instance (R:ℕ) (x y:ℕ) (v:Vec):Decidable (rowLaw R x y v):=by unfold rowLaw;infer_instance

set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 8192
theorem lifts : ∀a b c:Type6,∀v w u:Bool,
    let g:=key a b c
    let j:=key (pick a v) (pick b w) (pick c u)
    g∈[0,1,4,22,44,55,111,112,122,222,233] → g∈changes j:=by decide +kernel

theorem reachable : ∀a b c:Type6,∀x y:Fin 4,
    let g:=key a b c
    deck (pointCode g x y)≠[] → g∈[0,1,4,22,44,55,111,112,122,222,233]:=by decide +kernel

theorem changesFor {R S:K→ℕ} (H:Refines R S) (X:x≤3) (Y:y≤3)
    (Q:deck (pointCode (classOf R) x y)≠[]):classOf R∈changes (classOf S):=by
  let T (j:K):Type6:=⟨R j,Nat.lt_succ_iff.mpr (H j).1⟩
  have P:=reachable (T 0) (T 1) (T 2) ⟨x,by omega⟩ ⟨y,by omega⟩ Q
  obtain ⟨v,V⟩:=(H 0).2.2
  obtain ⟨w,W⟩:=(H 1).2.2
  obtain ⟨u,U⟩:=(H 2).2.2
  unfold classOf
  rw [←V,←W,←U]
  exact lifts (T 0) (T 1) (T 2) v w u P

#print axioms changesFor

end Torus.Pencil.Fuse.Wing
