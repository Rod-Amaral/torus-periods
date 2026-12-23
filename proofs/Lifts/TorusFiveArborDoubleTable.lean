import TorusFiveArborDoublePrefix
namespace Torus.Projection.Box.Cycle.Pattern
open Finset Torus.Shear Rigid Torus.Compression.Pivot.Rows.Sample
open scoped Classical
variable {r h l t:ℕ} {u v w u₁ v₁ w₁:ℕ→Bool}
variable {ι:Type} {p q a b k m n:ℕ} {S T V W:Finset ι} {i j:ι} {f:ι→Point}

abbrev Site:=Fin 3
abbrev Kind:=Fin 16

def key (b x y z:Bool):Kind:=
  match b,x,y,z with
  | false,false,false,false=>0
  | true,false,false,false=>1
  | false,false,true,false=>2
  | false,false,true,true=>3
  | false,true,false,false=>4
  | false,true,true,true=>5
  | true,true,false,false=>6
  | false,true,true,false=>7
  | false,false,false,true=>8
  | true,false,true,false=>9
  | true,false,false,true=>10
  | true,false,true,true=>11
  | false,true,false,true=>12
  | true,true,true,false=>13
  | true,true,false,true=>14
  | true,true,true,true=>15

def entry (i:Kind):ℕ:=
  [0,8,2,6,1,7,9,3,4,10,12,14,5,11,13,15][i.val]?.getD 0

def lane (i:Kind) (d:Site):Bool:=(entry i).testBit d.val

def row (i:Kind) (d:Site):ℕ:=
  let z:=([(2,2,0),
    (0,0,1),
    (0,4,2),
    (2,0,0),
    (0,6,1),
    (0,2,0),
    (2,7,2),
    (2,3,2),
    (1,4,1),
    (1,2,0),
    (3,5,2),
    (3,5,2),
    (1,2,2),
    (1,6,1),
    (3,1,1),
    (3,1,1)]:List (ℕ×ℕ×ℕ))[i.val]?.getD (0,0,0)
  match d.val with
  | 0=>z.1
  | 1=>z.2.1
  | _=>z.2.2

def tag (i:Kind) (d:Site):Word:=(row i d).testBit

theorem read_key:∀b x y z:Bool,
    (entry (key b x y z)).testBit 3=b ∧ lane (key b x y z) 0=x ∧
    lane (key b x y z) 1=y ∧ lane (key b x y z) 2=z:=by decide +kernel

theorem restore:∀i:Kind,key ((entry i).testBit 3) (lane i 0) (lane i 1) (lane i 2)=i:=by
  decide +kernel

theorem row_small:∀i:Kind,∀d:Site,row i d<2^3:=by decide +kernel

def distinguish (i j k:Kind) (d:Site):Prop:=
  lane i d≠lane j d ∧ Fork 3 (tag i d) (tag j d) (tag k d)

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem table:∀i j k:Kind,i≠j → i≠k → j≠k → ∃d:Site,
    distinguish i j k d ∨ distinguish j k i d ∨ distinguish k i j d:=by
  unfold distinguish Fork
  decide +kernel

def adjacent (i j:Kind):Prop:=∀d:Site,lane i d=lane j d ∨ tag i d 0≠tag j d 0

theorem circuit:adjacent 0 1 ∧ adjacent 1 10 ∧ adjacent 10 3 ∧ adjacent 3 14 ∧ adjacent 14 0:=by
  unfold adjacent
  decide +kernel

#print axioms table
#print axioms circuit

end Torus.Projection.Box.Cycle.Pattern
