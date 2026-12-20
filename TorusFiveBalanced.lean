import TorusFiveCore

/-! A short obstruction for the uniform 2,2,1 pattern after normalization.
    The two orientations give two opposite pairs of signs in F5. -/
namespace Torus.Five.Balanced
open Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def Sign (x : K) := x = 1 ∨ x = -1

theorem pair {a b c d : K} (ha : Sign a) (hb : Sign b) (hc : Sign c) (hd : Sign d)
    (e : a+b+2*(c+d)=0) : b = -a ∧ d = -c := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;>
      revert e <;> decide +kernel

theorem cancel {a b c d e f : K} (ha : Sign a) (hb : Sign b) (hc : Sign c)
    (hd : Sign d) (he : Sign e) (hf : Sign f)
    (line : a-c+d-e+f=0) (other : b+2*c-2*d-f=0) : False := by
  have signs : c = -a ∧ d = a ∧ e = -a ∧ f = a := by
    clear other hb b
    rcases ha with rfl|rfl <;> rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;>
      rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> revert line <;> decide +kernel
  obtain ⟨e1,e2,e3,e4⟩ := signs
  rw [e1,e2,e4] at other
  have q : (5:K) = 0 := by decide
  have : b = 0 := by linear_combination other + a*q
  rw [this] at hb
  exact (by unfold Sign;decide : ¬ Sign 0) hb

structure Model where
  X : K → K
  U : K → K
  V : K → K
  E : K → K
  L : K

namespace Model
variable (M : Model)

def R (i j : K) :=
  let k := (i+j)*3
  let h := (j-i)*3
  let c : K := ((rep i + rep j - 2*rep k)/5:ℤ)
  M.X i + M.X j - 2*M.X k + c*M.L - h*(M.U i+M.V j-2*M.E k)

theorem reduce (i j k h c : K) (hk : (i+j)*3 = k) (hh : (j-i)*3 = h)
    (hc : (((rep i + rep j - 2*rep k)/5:ℤ):K) = c) :
    M.R i j = M.X i + M.X j - 2*M.X k + c*M.L - h*(M.U i+M.V j-2*M.E k) := by
  unfold R
  dsimp only
  rw [hk,hh,hc]

theorem r01 : M.R 0 1 = M.X 0 + M.X 1 - 2*M.X 3 + (-1)*M.L -
    (-2)*(M.U 0+M.V 1-2*M.E 3) :=
  M.reduce _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r02 : M.R 0 2 = M.X 0 + M.X 2 - 2*M.X 1 + 0*M.L -
    1*(M.U 0+M.V 2-2*M.E 1) :=
  M.reduce _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r03 : M.R 0 3 = M.X 0 + M.X 3 - 2*M.X 4 + (-1)*M.L -
    (-1)*(M.U 0+M.V 3-2*M.E 4) :=
  M.reduce _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r04 : M.R 0 4 = M.X 0 + M.X 4 - 2*M.X 2 + 0*M.L -
    2*(M.U 0+M.V 4-2*M.E 2) :=
  M.reduce _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r10 : M.R 1 0 = M.X 1 + M.X 0 - 2*M.X 3 + (-1)*M.L -
    2*(M.U 1+M.V 0-2*M.E 3) :=
  M.reduce _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r12 : M.R 1 2 = M.X 1 + M.X 2 - 2*M.X 4 + (-1)*M.L -
    (-2)*(M.U 1+M.V 2-2*M.E 4) :=
  M.reduce _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r13 : M.R 1 3 = M.X 1 + M.X 3 - 2*M.X 2 + 0*M.L -
    1*(M.U 1+M.V 3-2*M.E 2) :=
  M.reduce _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r14 : M.R 1 4 = M.X 1 + M.X 4 - 2*M.X 0 + 1*M.L -
    (-1)*(M.U 1+M.V 4-2*M.E 0) :=
  M.reduce _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r20 : M.R 2 0 = M.X 2 + M.X 0 - 2*M.X 1 + 0*M.L -
    (-1)*(M.U 2+M.V 0-2*M.E 1) :=
  M.reduce _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r21 : M.R 2 1 = M.X 2 + M.X 1 - 2*M.X 4 + (-1)*M.L -
    2*(M.U 2+M.V 1-2*M.E 4) :=
  M.reduce _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r23 : M.R 2 3 = M.X 2 + M.X 3 - 2*M.X 0 + 1*M.L -
    (-2)*(M.U 2+M.V 3-2*M.E 0) :=
  M.reduce _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r24 : M.R 2 4 = M.X 2 + M.X 4 - 2*M.X 3 + 0*M.L -
    1*(M.U 2+M.V 4-2*M.E 3) :=
  M.reduce _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r30 : M.R 3 0 = M.X 3 + M.X 0 - 2*M.X 4 + (-1)*M.L -
    1*(M.U 3+M.V 0-2*M.E 4) :=
  M.reduce _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r31 : M.R 3 1 = M.X 3 + M.X 1 - 2*M.X 2 + 0*M.L -
    (-1)*(M.U 3+M.V 1-2*M.E 2) :=
  M.reduce _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r32 : M.R 3 2 = M.X 3 + M.X 2 - 2*M.X 0 + 1*M.L -
    2*(M.U 3+M.V 2-2*M.E 0) :=
  M.reduce _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r34 : M.R 3 4 = M.X 3 + M.X 4 - 2*M.X 1 + 1*M.L -
    (-2)*(M.U 3+M.V 4-2*M.E 1) :=
  M.reduce _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r40 : M.R 4 0 = M.X 4 + M.X 0 - 2*M.X 2 + 0*M.L -
    (-2)*(M.U 4+M.V 0-2*M.E 2) :=
  M.reduce _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r41 : M.R 4 1 = M.X 4 + M.X 1 - 2*M.X 0 + 1*M.L -
    1*(M.U 4+M.V 1-2*M.E 0) :=
  M.reduce _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r42 : M.R 4 2 = M.X 4 + M.X 2 - 2*M.X 3 + 0*M.L -
    (-1)*(M.U 4+M.V 2-2*M.E 3) :=
  M.reduce _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r43 : M.R 4 3 = M.X 4 + M.X 3 - 2*M.X 1 + 1*M.L -
    2*(M.U 4+M.V 3-2*M.E 1) :=
  M.reduce _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem id0 :
    -2*M.R 0 1 - M.R 0 3 - 2*M.R 1 0 - M.R 1 3 + M.R 2 3 + 2*M.R 2 4 - M.R 3 0 - M.R 3 1 + M.R 3 2 + M.R 3 4 + 2*M.R 4 2 + M.R 4 3 = 0 := by
  rw [r01,r03,r10,r13,r23,r24,r30,r31,r32,r34,r42,r43]
  have q : (5:K) = 0 := by decide
  linear_combination (-2*M.X 0 - 2*M.X 1 + 2*M.X 2 + 2*M.X 4 - M.U 0 + M.U 1 + M.V 0 - M.V 1 + 2*M.L) * q

theorem id1 :
    -M.R 0 1 - M.R 0 4 - M.R 1 0 - M.R 1 2 - M.R 2 1 - M.R 2 3 - M.R 3 2 - M.R 3 4 - M.R 4 0 - M.R 4 3 = 0 := by
  rw [r01,r04,r10,r12,r21,r23,r32,r34,r40,r43]
  ring

theorem id2 :
    2*M.R 0 1 - M.R 0 2 + 2*M.R 1 0 - M.R 1 4 - M.R 2 0 - M.R 2 3 + 2*M.R 2 4 - M.R 3 2 - M.R 3 4 - M.R 4 1 + 2*M.R 4 2 - M.R 4 3 = 0 := by
  rw [r01,r02,r10,r14,r20,r23,r24,r32,r34,r41,r42,r43]
  have q : (5:K) = 0 := by decide
  linear_combination (2*M.X 0 + 2*M.X 1 - 4*M.X 3 + M.U 0 - M.U 1 - M.U 2 + M.U 4 - M.V 0 + M.V 1 + M.V 2 - M.V 4 - 2*M.L) * q

theorem id3 :
    -M.R 0 1 + 2*M.R 0 2 - 2*M.R 0 4 - 2*M.R 1 0 + M.R 1 3 + 2*M.R 1 4 + M.R 2 0 - 2*M.R 2 3 + 2*M.R 2 4 + 2*M.R 3 1 - M.R 3 2 - 2*M.R 3 4 = 0 := by
  rw [r01,r02,r04,r10,r13,r14,r20,r23,r24,r31,r32,r34]
  have q : (5:K) = 0 := by decide
  linear_combination (M.U 1 - M.U 2 + M.V 0 - M.V 3 + 2*M.E 1 - 2*M.E 2) * q

theorem id4 :
    2*M.R 0 2 - M.R 0 3 + M.R 0 4 + 2*M.R 1 0 - M.R 1 3 - 2*M.R 1 4 + 2*M.R 2 0 - 2*M.R 2 1 + M.R 2 4 - 2*M.R 3 0 + M.R 3 1 - M.R 3 2 = 0 := by
  rw [r02,r03,r04,r10,r13,r14,r20,r21,r24,r30,r31,r32]
  have q : (5:K) = 0 := by decide
  linear_combination (2*M.X 0 - 2*M.X 1 - 2*M.X 3 + 2*M.X 4 - M.U 0 - M.U 1 + M.U 2 + M.U 3 + M.V 1 - M.V 4 + 2*M.E 3 - 2*M.E 4) * q

theorem id5 :
    M.R 1 2 + 2*M.R 1 3 + M.R 2 1 - 2*M.R 2 4 + 2*M.R 3 1 - M.R 3 4 - 2*M.R 4 2 - M.R 4 3 = M.L := by
  rw [r12,r13,r21,r24,r31,r34,r42,r43]
  have q : (5:K) = 0 := by decide
  linear_combination (2*M.X 1 - 2*M.X 2 + 2*M.X 3 - 2*M.X 4 - M.L) * q

#print axioms id5
end Model
end Torus.Five.Balanced
