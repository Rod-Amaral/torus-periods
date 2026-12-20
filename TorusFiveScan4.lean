import TorusFiveScan

/-! Frequency check with 4 occurrences of one value in the starting row. -/
namespace Torus.Five.Profile.Test
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem scan4 : scan (one 4) = true := by decide +kernel
#print axioms scan4
end Torus.Five.Profile.Test
