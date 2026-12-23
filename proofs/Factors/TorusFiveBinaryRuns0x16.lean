import TorusFiveBinaryStage

namespace Torus.BinaryThree.Test16
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000

theorem run_0_16_0 : stage 0 16 0 = true := by decide +kernel
theorem run_0_16_2 : stage 0 16 2 = true := by decide +kernel
theorem run_0_16_4 : stage 0 16 4 = true := by decide +kernel
theorem run_0_16_6 : stage 0 16 6 = true := by decide +kernel
theorem run_0_16_8 : stage 0 16 8 = true := by decide +kernel
theorem run_0_16_10 : stage 0 16 10 = true := by decide +kernel
theorem run_0_16_12 : stage 0 16 12 = true := by decide +kernel
theorem run_0_16_14 : stage 0 16 14 = true := by decide +kernel
theorem run_0_16_16 : stage 0 16 16 = true := by decide +kernel
theorem run_0_16_18 : stage 0 16 18 = true := by decide +kernel
theorem run_0_16_20 : stage 0 16 20 = true := by decide +kernel
theorem run_0_16_22 : stage 0 16 22 = true := by decide +kernel
theorem run_0_16_24 : stage 0 16 24 = true := by decide +kernel
theorem run_0_16_26 : stage 0 16 26 = true := by decide +kernel
theorem run_0_16_28 : stage 0 16 28 = true := by decide +kernel
theorem run_0_16_30 : stage 0 16 30 = true := by decide +kernel

#print axioms run_0_16_30
end Torus.BinaryThree.Test16
