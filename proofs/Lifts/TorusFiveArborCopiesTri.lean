import TorusFiveArborCopiesSpread
namespace Torus.Projection.Box.Copies.Secant
open Finset Torus.Shear Rigid Torus.Pencil Torus.Tree Torus.Paired
open scoped Classical
variable {ι κ:Type} {p q a b k m n r s t d:ℕ}
variable {f:ι→Point} {V W U:Finset ι} {i j l:ι}
variable {x y z u v w c d:ZMod p} {A B:ZMod p→ZMod p}

def delta (c d x:ZMod p):ZMod p:=c*x^2+d*x

def hits (c d x y t:ZMod p):Prop:=
  x≠y ∧ delta c d x≠0 ∧ (t-x)*(t-y)+delta c d t=0

def Triangles (p:ℕ):Prop:=
  ∀ c d:ZMod p,c+1≠0 → (c≠0 ∨ d≠0) → ∃x y z u v w:ZMod p,
    hits c d x y u ∧ hits c d y z v ∧ hits c d z x w

abbrev R:=ZMod 29
abbrev Witness:=R×R×R×R×R×R
def data (i:ℕ):Witness:=
  [(0,0,0,0,0,0),
    (1,2,4,19,9,5),
    (1,3,5,5,11,4),
    (1,2,17,3,16,7),
    (1,5,18,16,7,2),
    (1,4,9,8,1,25),
    (1,4,7,19,3,4),
    (1,3,4,18,21,10),
    (1,2,6,17,18,12),
    (1,2,14,13,7,22),
    (1,3,9,16,19,4),
    (1,2,4,11,22,6),
    (1,3,4,12,11,20),
    (1,2,4,7,3,22),
    (1,2,11,14,10,4),
    (1,4,25,2,1,8),
    (1,7,8,15,1,2),
    (1,5,6,11,13,8),
    (1,3,9,19,23,7),
    (1,2,4,9,18,23),
    (1,3,5,20,4,6),
    (1,2,7,18,12,11),
    (1,2,3,6,13,2),
    (1,2,7,12,1,2),
    (1,3,11,13,4,2),
    (1,2,5,4,1,13),
    (1,2,4,15,1,3),
    (1,3,9,4,5,6),
    (1,2,4,13,10,2),
    (1,4,9,13,10,3),
    (1,2,13,24,12,15),
    (1,2,8,4,25,13),
    (1,2,8,19,11,3),
    (1,3,4,4,8,24),
    (1,2,4,9,15,6),
    (1,3,15,2,19,24),
    (1,6,7,24,3,2),
    (1,3,4,17,5,19),
    (1,3,9,10,12,15),
    (1,2,6,8,7,4),
    (1,2,15,20,4,3),
    (1,4,15,9,8,5),
    (1,6,9,19,13,20),
    (1,3,7,13,16,10),
    (1,2,5,10,3,13),
    (1,2,7,6,8,13),
    (1,3,13,24,15,3),
    (1,6,9,17,10,5),
    (1,4,11,15,8,10),
    (1,3,5,19,7,24),
    (1,2,8,3,4,20),
    (1,4,9,8,20,2),
    (1,2,3,15,11,9),
    (1,2,3,17,4,5),
    (1,2,3,5,1,6),
    (1,5,9,10,22,24)][i]?.getD (0,0,0,0,0,0)

def trial (c d:R):Witness:=
  let (x,y,z,u,v,w):=data (if d=0 then c.val else 28+c.val)
  let a:=if d=0 then 1 else d
  (a*x,a*y,a*z,a*u,a*v,a*w)

def succeeds (c d:R):Prop:=
  let T:=trial c d
  hits c d T.1 T.2.1 T.2.2.2.1 ∧ hits c d T.2.1 T.2.2.1 T.2.2.2.2.1 ∧
  hits c d T.2.2.1 T.1 T.2.2.2.2.2

set_option maxHeartbeats 32000000 in
set_option synthInstance.maxSize 5000 in
set_option maxRecDepth 8192 in
theorem tested:∀c d:R,c+1≠0 → (c≠0 ∨ d≠0) → succeeds c d:=by
  simp only [succeeds,hits]
  decide +kernel

theorem triangles29:Triangles 29:=by
  intro c d N K
  let T:=trial c d
  exact ⟨T.1,T.2.1,T.2.2.1,T.2.2.2.1,T.2.2.2.2.1,T.2.2.2.2.2,tested c d N K⟩

#print axioms triangles29

end Torus.Projection.Box.Copies.Secant
