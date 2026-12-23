import TorusFiveTwentyFourFlat

/-! Four slope classes of the eight-by-sixteen rectangle. -/
namespace Torus.Rectangle8
open Torus.TwentyFour (ok3)
abbrev H := ZMod 8
def X (t a : H) := t*(2*a+1)
def other (m t a : H) := t-m*(2*a+1)

abbrev profile (m a b c d : H) :=
  other m 0 a ≠ other m 2 b ∧ other m 0 a ≠ other m 4 c ∧ other m 0 a ≠ other m 6 d ∧
  other m 2 b ≠ other m 4 c ∧ other m 2 b ≠ other m 6 d ∧ other m 4 c ≠ other m 6 d ∧
  ok3 (X 0 a) (X 2 b) (X 4 c) a b c ∧ ok3 (X 0 a) (X 2 b) (X 6 d) a b d ∧
  ok3 (X 0 a) (X 4 c) (X 6 d) a c d ∧ ok3 (X 2 b) (X 4 c) (X 6 d) b c d

abbrev off (i j k a b y : H) :=
  (X j b-X i a)*(y-a) ≠ (X k y-X i a)*(b-a)

abbrev spare (a b c d k y : H) :=
  off 0 2 k a b y ∧ off 0 4 k a c y ∧ off 0 6 k a d y ∧
  off 2 4 k b c y ∧ off 2 6 k b d y ∧ off 4 6 k c d y

abbrev fixed (a b c d : H) := 4*a=4*b ∧ 4*a=4*c ∧ 4*a=4*d

abbrev agree (a b c d k q : H) :=
  ∃ h : H, ∀ y : H, (spare a b c d k y ∨ spare a b c d (k+4) y) → q*y=h

set_option maxHeartbeats 32000000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1600000

theorem first : ∀ a b c d : H, profile 1 a b c d →
    (∃ y, spare a b c d 1 y) →
    4*a≠4*c ∧ 4*b≠4*d ∧ (agree a b c d 1 4 ∨ agree a b c d 3 4) := by
  decide +kernel

theorem second : ∀ a b c d : H, profile 2 a b c d →
    (∃ y, spare a b c d 1 y) →
    (∃ h : H, ∀ y : H, (spare a b c d 1 y ∨ spare a b c d 3 y ∨
      spare a b c d 5 y ∨ spare a b c d 7 y) → 4*y=h) ∧
    (fixed a b c d → 2*a≠2*c ∧ 2*b≠2*d ∧ agree a b c d 1 2) := by
  decide +kernel

#print axioms first
#print axioms second
end Torus.Rectangle8
