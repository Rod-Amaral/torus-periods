import TorusResearchShare

open Torus.Mirror

theorem Torus.Mirror.Spin.cutoffs :
    Spin.threshold 4 = 6560000000000000000 ∧ Spin.threshold 6 = 14760000000000000000 ∧
    Spin.threshold 4 < Spin.former_threshold 4 := by decide +kernel

#print axioms Pivot.many
#print axioms Pivot.reach
#print axioms Pivot.span
#print axioms Spin.cutoffs
#print axioms Spin.Closed.majority
#print axioms Spin.common
#print axioms Spin.color_needed
#print axioms Spin.twice_primes
#print axioms Spin.odd_choice
#print axioms Torus.Transversal.triangle_first
