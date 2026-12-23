import TorusFiveBinaryPacked

namespace Torus.BinaryThree.Test16

def stage (u y z : ℕ) :=
  let b := bitset 8 y
  let p := bitset 0 0 ||| bitset 1 u
  let q := bitset 0 0 &&& bitset 1 u
  let p' := p ||| b
  let q' := q ||| (p &&& b)
  let c := bitset 4 z
  ((q &&& b) != 0) || ((q' &&& c) != 0) ||
    quick [12,2,10,6,14,9,5,13,3] ((u <<< 5) ||| (y <<< 40) ||| (z <<< 20))
      (p' ||| c) (q' ||| (p' &&& c))
variable {f : ℕ → ℕ}
theorem false_small (a : Shape f) : small (f 1) (f 8) = false := by
  have empty : State f [] 0 0 0 := by
    constructor
    · simp
    · intro i;simp [read]
    · simp
    simp
  have one := empty.put (a.size 0) (by decide) (by decide)
  have both := one.put (a.size 1) (by decide) (by decide)
  simp only [a.zero,Nat.zero_shiftLeft,Nat.zero_or,Nat.zero_and] at both
  have e := both.free a (show 8<16 by decide) (by decide)
  have st := both.put (a.size 8) (by decide) (by decide)
  unfold small
  dsimp only
  rw [packed (by decide : 0<16) (by decide : 0<32),packed (by decide : 1<16) (a.size 1),
    packed (by decide : 8<16) (a.size 8),e,quick_sound a _ (by decide) st]
  simp

theorem false_stage (a : Shape f) : stage (f 1) (f 8) (f 4) = false := by
  have empty : State f [] 0 0 0 := by
    constructor
    · simp
    · intro i;simp [read]
    · simp
    simp
  have one := empty.put (a.size 0) (by decide) (by decide)
  have both := one.put (a.size 1) (by decide) (by decide)
  simp only [a.zero,Nat.zero_shiftLeft,Nat.zero_or,Nat.zero_and] at both
  have e := both.free a (show 8<16 by decide) (by decide)
  have st := both.put (a.size 8) (by decide) (by decide)
  have d := st.free a (show 4<16 by decide) (by decide)
  have fin := st.put (a.size 4) (by decide) (by decide)
  unfold stage
  dsimp only
  rw [packed (by decide : 0<16) (by decide : 0<32),packed (by decide : 1<16) (a.size 1),
    packed (by decide : 8<16) (a.size 8),packed (by decide : 4<16) (a.size 4),
    e,d,quick_sound a _ (by decide) fin]
  simp

#print axioms false_small
#print axioms false_stage
end Torus.BinaryThree.Test16
