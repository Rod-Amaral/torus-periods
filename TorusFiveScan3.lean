import TorusFiveScan

/-! Frequency check with 3 occurrences of one value in the starting row. -/
namespace Torus.Five.Profile.Test
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem scan3 : scan (one 3) = true := by decide +kernel
#print axioms scan3
end Torus.Five.Profile.Test
