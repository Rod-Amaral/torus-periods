import TorusFiveTest

/-! Three equal values in the starting row leave no freedom in a balanced direction. -/
namespace Torus.Five.Profile.Test
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192

theorem balanced3 : check (one 3) = true := by decide +kernel

#print axioms balanced3
end Torus.Five.Profile.Test
