import TorusFiveBinaryRuns0
import TorusFiveBinaryRuns1
import TorusFiveBinaryRuns0x16
import TorusFiveBinaryRuns1x0
import TorusFiveBinaryRuns1x16
import TorusFiveBinaryLower

namespace Torus.BinaryThree.Test16

private theorem pieces (u y z : ℕ) (hu : u<2) (hy : y<32) (ey : y%4=0) (hz : z<32) (ez : z%2=0) :
    small u y=true ∨ stage u y z=true := by
  have div4 : y=0 ∨ y=4 ∨ y=8 ∨ y=12 ∨ y=16 ∨ y=20 ∨ y=24 ∨ y=28 := by omega
  have div2 : z=0 ∨ z=2 ∨ z=4 ∨ z=6 ∨ z=8 ∨ z=10 ∨ z=12 ∨ z=14 ∨ z=16 ∨ z=18 ∨ z=20 ∨ z=22 ∨ z=24 ∨ z=26 ∨ z=28 ∨ z=30 := by omega
  rcases (show u=0 ∨ u=1 by omega) with rfl|rfl <;>
    rcases div4 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl run_0_0
  · exact Or.inl run_0_4
  · exact Or.inl run_0_8
  · exact Or.inl run_0_12
  · right
    rcases div2 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact run_0_16_0
    · exact run_0_16_2
    · exact run_0_16_4
    · exact run_0_16_6
    · exact run_0_16_8
    · exact run_0_16_10
    · exact run_0_16_12
    · exact run_0_16_14
    · exact run_0_16_16
    · exact run_0_16_18
    · exact run_0_16_20
    · exact run_0_16_22
    · exact run_0_16_24
    · exact run_0_16_26
    · exact run_0_16_28
    · exact run_0_16_30
  · exact Or.inl run_0_20
  · exact Or.inl run_0_24
  · exact Or.inl run_0_28
  · right
    rcases div2 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact run_1_0_0
    · exact run_1_0_2
    · exact run_1_0_4
    · exact run_1_0_6
    · exact run_1_0_8
    · exact run_1_0_10
    · exact run_1_0_12
    · exact run_1_0_14
    · exact run_1_0_16
    · exact run_1_0_18
    · exact run_1_0_20
    · exact run_1_0_22
    · exact run_1_0_24
    · exact run_1_0_26
    · exact run_1_0_28
    · exact run_1_0_30
  · exact Or.inl run_1_4
  · exact Or.inl run_1_8
  · exact Or.inl run_1_12
  · right
    rcases div2 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact run_1_16_0
    · exact run_1_16_2
    · exact run_1_16_4
    · exact run_1_16_6
    · exact run_1_16_8
    · exact run_1_16_10
    · exact run_1_16_12
    · exact run_1_16_14
    · exact run_1_16_16
    · exact run_1_16_18
    · exact run_1_16_20
    · exact run_1_16_22
    · exact run_1_16_24
    · exact run_1_16_26
    · exact run_1_16_28
    · exact run_1_16_30
  · exact Or.inl run_1_20
  · exact Or.inl run_1_24
  · exact Or.inl run_1_28

theorem exclude16 : ¬Transversal 3 := by
  intro t
  obtain ⟨f,h⟩ := normalized t
  have y := h.eight 8 0 (by decide)
  have z := h.four 4 0 (by decide)
  rw [h.zero] at y z
  rcases pieces _ _ _ h.one (h.size 8) y (h.size 4) z with s|s
  · exact Bool.false_ne_true ((false_small h).symm.trans s)
  exact Bool.false_ne_true ((false_stage h).symm.trans s)

theorem no1152 : ¬HasCap 48 1152 96 :=
  fun cap => exclude16 (obstruction (n:=3) (by decide) cap)

theorem width48_lower {L : ℕ} (p : SetPeriod 48 L) : 6912 ∣ L :=
  lower48 exclude16 p

#print axioms exclude16
#print axioms no1152
#print axioms width48_lower
end Torus.BinaryThree.Test16
