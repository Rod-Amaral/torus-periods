import TorusFiveBinaryStage

namespace Torus.BinaryThree.Test16
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000

theorem run_1_0_0 : stage 1 0 0 = true := by decide +kernel
theorem run_1_0_2 : stage 1 0 2 = true := by decide +kernel
theorem run_1_0_4 : stage 1 0 4 = true := by decide +kernel
theorem run_1_0_6 : stage 1 0 6 = true := by decide +kernel
theorem run_1_0_8 : stage 1 0 8 = true := by decide +kernel
theorem run_1_0_10 : stage 1 0 10 = true := by decide +kernel
theorem run_1_0_12 : stage 1 0 12 = true := by decide +kernel
theorem run_1_0_14 : stage 1 0 14 = true := by decide +kernel
theorem run_1_0_16 : stage 1 0 16 = true := by decide +kernel
theorem run_1_0_18 : stage 1 0 18 = true := by decide +kernel
theorem run_1_0_20 : stage 1 0 20 = true := by decide +kernel
theorem run_1_0_22 : stage 1 0 22 = true := by decide +kernel
theorem run_1_0_24 : stage 1 0 24 = true := by decide +kernel
theorem run_1_0_26 : stage 1 0 26 = true := by decide +kernel
theorem run_1_0_28 : stage 1 0 28 = true := by decide +kernel
theorem run_1_0_30 : stage 1 0 30 = true := by decide +kernel

#print axioms run_1_0_30
end Torus.BinaryThree.Test16
