import TorusFiveMirrorCoeff
namespace Torus.Mirror
open Finset Torus.Tree Torus.RowGraph
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {f : ZMod p → ZMod p} {x y : ZMod p}

structure Both (f : F→F) : Prop where
  pos : Clean (alter f 1)
  neg : Clean (alter f (-1))

def B (f : F→F) (x : F) := x*delta f x
def D (f : F→F) (x : F) := x*(term (alter f 1) x-term (alter f (-1)) x)
def U (f : F→F) (x : F) := -2*x^2*(f x+B f x)+x*D f x
def V (f : F→F) (x : F) := 8*x*f x-D f x
def W (f : F→F) (x : F) := 2*(B f x-f x)
def kernel (f : F→F) (x y : F) := U f y+x*V f y+x^2*W f y

theorem kernel_self (f : F→F) (x : F) : kernel f x x = 4*x^2*f x := by
  unfold kernel U V W
  ring

theorem Both.symmetry (h : Both f) (odd : 2<p) (hx : x≠0) (hy : y≠0) :
    kernel f x y = kernel f y x := by
  by_cases ne : x=y
  · rw [ne]
  have e (a) (ha : Clean (alter f a)) := ha.identity hx hy ne
  have g := e _ h.pos
  have k := e _ h.neg
  rw [h.pos.eval hx,h.pos.eval hy,alter_slope f _ ne,alter_coeff odd h.pos hx,
    alter_coeff odd h.pos hy] at g
  rw [h.neg.eval hx,h.neg.eval hy,alter_slope f _ ne,alter_coeff odd h.neg hx,
    alter_coeff odd h.neg hy] at k
  unfold kernel U V W B D
  linear_combination (y-x)*(g-k) - 2*(4*x*y-x^2-y^2)*line_eq f ne

#print axioms Both.symmetry
end Torus.Mirror
