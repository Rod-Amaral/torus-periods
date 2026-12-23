import TorusFiveWingRows
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

def ruling (g x y:ℕ):Bool:=
  if g==113 then x==0||y==0||x+y≥15
  else if g==133 then x==9&&y==9
  else if g==333||g==344 then false
  else if g==446 then max x y==4 && (min x y==1||min x y==4)
  else if g==566 then x==0||y==0
  else if g==777 then x≤4 && y≤4
  else true
def trio (a b c:Vec):Map':=fun i=>if i=0 then row a else if i=1 then row b else row c
def ShapesValid (g a b:ℕ):Prop :=∀v∈available a,∀w∈available b,∀t∈available b,∀x y:Fin 10,
  ruling g x y=false → ¬within (trio v w t) x y
set_option synthInstance.maxSize 5000
instance (g a b:ℕ):Decidable (ShapesValid g a b):=by unfold ShapesValid;infer_instance
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
theorem r113 : ShapesValid 113 3 1:=by decide +kernel
theorem r133 : ShapesValid 133 1 3:=by decide +kernel
theorem r333 : ShapesValid 333 3 3:=by decide +kernel
theorem r344 : ShapesValid 344 3 4:=by decide +kernel
theorem r446 : ShapesValid 446 6 4:=by decide +kernel
theorem r566 : ShapesValid 566 5 6:=by decide +kernel

#print axioms r566

end Torus.Pencil.Fuse.Wing
