import TorusPlaneLine
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.FieldTheory.Finite.Basic

namespace Torus
abbrev XY (p : ℕ) := ZMod p × ZMod p

variable {p : ℕ}
def xy (p : ℕ) (A : Point) : XY p := (A.1,A.2)
def det (x y z : XY p) := (y.1-x.1)*(z.2-x.2) - (y.2-x.2)*(z.1-x.1)
def Arc (s : Finset (XY p)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≠ y → x ≠ z → y ≠ z → det x y z ≠ 0

def Form (f : XY p → ZMod p) : Prop :=
  ∃ a b c : ZMod p, ∀ x, f x = a*x.1 + b*x.2 + c

structure Tangents (s : Finset (XY p)) (d : ℕ) where
  scale : XY p → ZMod p
  lines : XY p → Fin d → XY p → ZMod p
  form : ∀ x ∈ s, ∀ i, Form (lines x i)
  van : ∀ x ∈ s, ∀ i, lines x i x = 0
  nz : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → scale x * ∏ i, lines x i y ≠ 0
  sym : ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
    scale x * ∏ i, lines x i y = (-1:ZMod p)^(d+1) * (scale y * ∏ i, lines y i x)

structure Chart (s : Finset (XY p)) where
  O : XY p
  mem : O ∈ s
  W : XY p → ZMod p
  X : XY p → ZMod p
  Y : XY p → ZMod p
  param : XY p → ZMod p
  nz : ∀ x ∈ s, x ≠ O → W x ≠ 0
  valX : ∀ x ∈ s, x ≠ O → X x = W x * param x
  valY : ∀ x ∈ s, x ≠ O → Y x = W x * (param x)^2
  inj : ∀ x ∈ s, x ≠ O → ∀ y ∈ s, y ≠ O → param x = param y → x = y
  span : ∀ f, Form f → ∃ a b c : ZMod p, ∀ x, f x = a*W x + b*X x + c*Y x
  ext : ∀ z, z ∉ s → (X z)^2 - W z * Y z ≠ 0

end Torus
