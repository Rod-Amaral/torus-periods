import TorusFiveBinaryStage

namespace Torus.BinaryThree.Test16
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000

theorem run_1_4 : small 1 4 = true := by decide +kernel
theorem run_1_8 : small 1 8 = true := by decide +kernel
theorem run_1_12 : small 1 12 = true := by decide +kernel
theorem run_1_20 : small 1 20 = true := by decide +kernel
theorem run_1_24 : small 1 24 = true := by decide +kernel
theorem run_1_28 : small 1 28 = true := by decide +kernel

#print axioms run_1_28
end Torus.BinaryThree.Test16
