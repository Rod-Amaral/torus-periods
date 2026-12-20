import TorusFiveBinaryScan

/-! Projective coordinates based at four points of an arc. -/
namespace Torus.BinaryCases.Seven
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
abbrev H := K × K × K

def vol (x y z : H) :=
  x.1*(y.2.1*z.2.2-y.2.2*z.2.1) +
  x.2.1*(y.2.2*z.1-y.1*z.2.2) + x.2.2*(y.1*z.2.1-y.2.1*z.1)

def hom (a b c x : P) : H := (det x b c,det a x c,det a b x)
def scaled (s x : H) : H := (s.1*x.1,s.2.1*x.2.1,s.2.2*x.2.2)
def first : H := (1,0,0)
def second : H := (0,1,0)
def third : H := (0,0,1)
def one : H := (1,1,1)
def aff (x : P) : H := (1,x.1,x.2)

theorem scales (s x y z : H) :
    vol (scaled s x) (scaled s y) (scaled s z) =
    s.1*s.2.1*s.2.2*vol x y z := by
  unfold vol scaled
  ring

theorem affine_vol (x y z : P) : vol (aff x) (aff y) (aff z) = det x y z := by
  unfold vol aff det
  ring

theorem wedge (a b c y z : P) :
    det a y c*det a b z - det a b y*det a z c = det a b c*det a y z := by
  unfold det
  ring

theorem cyclic (a b c : P) : det a b c = det b c a := by
  unfold det
  ring

theorem linear_vol (a b c x y z : P) :
    vol (hom a b c x) (hom a b c y) (hom a b c z) = det a b c^2 * det x y z := by
  have p := wedge a b c y z
  have q := wedge b c a y z
  have r := wedge c a b y z
  rw [← cyclic a b c,cyclic b y a,cyclic y a b,cyclic b z a,cyclic z a b,
    ← cyclic y b c,← cyclic z b c] at q
  rw [cyclic c a b,cyclic c y b,cyclic c z b,cyclic c a z,cyclic c a y] at r
  have w : det x b c * det a y z + det a x c * det b y z + det a b x * det c y z =
      det a b c * det x y z := by
    unfold det
    ring
  unfold vol hom
  dsimp only
  rw [p,q,r]
  linear_combination det a b c * w

def basis (a b c d : P) : H :=
  ((det d b c)⁻¹,(det a d c)⁻¹,(det a b d)⁻¹)
def change (a b c d x : P) : H := scaled (basis a b c d) (hom a b c x)
def repr (a b c d x : P) : P :=
  let v := change a b c d x
  (v.2.1/v.1,v.2.2/v.1)

structure Frame (a b c d : P) : Prop where
  abc : det a b c ≠ 0
  dbc : det d b c ≠ 0
  adc : det a d c ≠ 0
  abd : det a b d ≠ 0

variable {a b c d x y z : P}
theorem Frame.keeps (f : Frame a b c d) (h : det x y z ≠ 0) :
    vol (change a b c d x) (change a b c d y) (change a b c d z) ≠ 0 := by
  unfold change
  rw [scales,linear_vol]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero f.dbc) (inv_ne_zero f.adc))
    (inv_ne_zero f.abd)) (mul_ne_zero (pow_ne_zero _ f.abc) h)

#print axioms Frame.keeps
end Torus.BinaryCases.Seven
