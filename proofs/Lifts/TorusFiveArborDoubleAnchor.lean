import TorusFiveArborDoubleLaw
namespace Torus.Projection.Box.Cycle.Pattern.Anchor
open Finset Torus.Shear Rigid Torus.Compression.Pivot.Rows.Sample
set_option synthInstance.maxSize 5000
variable {r s h l t:ℕ} {u v w u₁ v₁ w₁:ℕ→Bool}
variable {ι:Type} {p q a b k m n:ℕ} {S T V W:Finset ι} {i j:ι} {f:ι→Point}

abbrev Cell:=Fin 24

def slot (b:Bool) (x:Fin 3) (y z:Bool):Cell:=
  ⟨8*x.val+4*y.toNat+2*z.toNat+b.toNat,by cases b <;> cases y <;> cases z <;>simp <;>omega⟩

def col (i:Cell):Fin 3:=⟨i.val/8,by omega⟩
def side (i:Cell):Bool:=i.val.testBit 0
def pos (i:Cell) (d:Site):Bool:=i.val.testBit (if d=1 then 2 else 1)

theorem read:∀b x y z,side (slot b x y z)=b ∧ col (slot b x y z)=x ∧
    pos (slot b x y z) 1=y ∧ pos (slot b x y z) 2=z:=by decide +kernel

theorem recover:∀i:Cell,slot (side i) (col i) (pos i 1) (pos i 2)=i:=by decide +kernel

def data (i:Cell):ℕ×ℕ×ℕ:=
  [(0,4,0),
    (1,2,2),
    (0,1,2),
    (2,14,0),
    (0,8,0),
    (1,10,2),
    (1,1,2),
    (2,6,0),
    (0,13,3),
    (1,5,2),
    (0,9,3),
    (2,10,0),
    (0,13,0),
    (1,5,3),
    (1,9,3),
    (2,2,0),
    (0,3,1),
    (1,11,2),
    (0,7,1),
    (2,6,0),
    (0,11,0),
    (1,3,1),
    (1,7,1),
    (2,14,0)][i.val]?.getD (0,0,0)

def fixed (i:Cell):Point:=((col i).val,(data i).1+3*((col i).val:ℤ)^2)

def digit (i:Cell) (d:Site):ℕ:=if d=1 then (data i).2.1 else (data i).2.2
def label (i:Cell) (d:Site):Word:=(digit i d).testBit
theorem small:∀i:Cell,∀d:Site,digit i d<2^4:=by decide +kernel

def separates (i j k:Cell) (d:Site):Prop:=
  pos i d≠pos j d ∧ Fork 4 (label i d) (label j d) (label k d)

set_option maxHeartbeats 44000000 in
set_option maxRecDepth 8192 in
theorem table24:∀i j k:Cell,i≠j → i≠k → j≠k →
    off 3 9 (fixed i) (fixed j) (fixed k)=true ∨
    ∃d:Site,d≠0 ∧ (separates i j k d ∨ separates j k i d ∨ separates k i j d):=by
  unfold separates Fork
  decide +kernel

def adjacent24 (i j:Cell):Prop:=
  (∃t c:Fin 3,(fixed i).1 ≡ (t.val:ℤ)*(fixed i).2+c.val [ZMOD 3] ∧
    (fixed j).1 ≡ (t.val:ℤ)*(fixed j).2+c.val [ZMOD 3]) ∧
  ∀d:Site,d≠0 → pos i d=pos j d ∨ label i d 0≠label j d 0

theorem ring24:adjacent24 0 1 ∧ adjacent24 1 8 ∧ adjacent24 8 3 ∧ adjacent24 3 13 ∧ adjacent24 13 0:=by
  unfold adjacent24
  decide +kernel

#print axioms table24
#print axioms ring24

end Torus.Projection.Box.Cycle.Pattern.Anchor
