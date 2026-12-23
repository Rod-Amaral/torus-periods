import TorusFiveBinaryStage

namespace Torus.BinaryThree.Test16
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000

theorem run_0_0 : small 0 0 = true := by decide +kernel
theorem run_0_4 : small 0 4 = true := by decide +kernel
theorem run_0_8 : small 0 8 = true := by decide +kernel
theorem run_0_12 : small 0 12 = true := by decide +kernel
theorem run_0_20 : small 0 20 = true := by decide +kernel
theorem run_0_24 : small 0 24 = true := by decide +kernel
theorem run_0_28 : small 0 28 = true := by decide +kernel

#print axioms run_0_28
end Torus.BinaryThree.Test16
