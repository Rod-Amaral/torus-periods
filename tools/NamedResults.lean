import TorusReview

/-!
Reader-facing names only. This file is a client of the frozen proof collection.
Each alias refers directly to a theorem in that collection. The printed types
below preserve every assumption, including the graph hypotheses at width 729.
-/
namespace Torus.Readers

/-- Every period M at width m > 1 satisfies m² ∣ 2M. -/
alias width_square_divides_twice_period := Torus.period_square

/-- The square of m times one copy of each repeated odd prime divides 2M. -/
alias repeated_odd_primes_strengthen_square_bound := Torus.odd_power_divisor

/-- The least period at width 2ᵃ is 2^(2a−1) for a positive. -/
alias binary_power_least_period := Torus.binary_least

/-- At an odd prime square the periods are precisely the positive multiples of p⁵. -/
alias odd_prime_square_period_iff := Torus.odd_square_iff

/-- Periods at prime cubes, including the two exceptions p = 2 and p = 5. -/
alias prime_cube_period_iff := Torus.all_prime_cubes_iff

/-- Periods at twice a prime, including the small cases. -/
alias twice_prime_period_iff := Torus.twice_prime_iff

/-- Least period when the prime factors meet the separation hypotheses. -/
alias separated_primes_least_period := Torus.formula_two_primes

/-- The arithmetic rule when the product of the primes is at least 6,400,000,000. -/
alias large_semiprime_least_period := Torus.Bridge.product_least

/-- The least period at width 81 is 59049 and divides every period. -/
alias least_period_81 := Torus.Pencil.Fuse.Wing.width81

/-- The least period at width 243 is 531441 and divides every period. -/
alias least_period_243 := Torus.Pencil.Fuse.Arbor.width243

/-- The exponent is at least 2a + 2 at width 3ᵃ for a ≥ 4. -/
alias ternary_exponent_lower_bound := Torus.Pencil.Fuse.Arbor.ternaryLower

/-- Two possible values at 729. This disjunction leaves the choice open. -/
alias least_period_729_two_candidates := Torus.Pencil.Fuse.Arbor.periods729

/-- Suffix extension criterion. The equivalence supplies no witness. -/
alias smaller_period_729_iff_prefix_exists := Torus.Compression.Repair.Prune.Switch.View.Mean.Last.width729

/-- A graph at exponent 14 cannot have five common output trits. -/
alias conditional_729_no_five_common_trits := Torus.Pencil.Arbor.Depth.BranchRay.Frostline.no_five

/-- If four trits agree in such a graph, at least 315 inputs agree at the fifth. -/
alias conditional_729_four_trits_force_315 := Torus.Pencil.Arbor.Depth.BranchRay.Gate.high729

/-- Under the extra group hypothesis at least 675 inputs match. -/
alias conditional_729_constant_group_forces_675 := Torus.Pencil.Arbor.Depth.BranchRay.Harbor.mass675

/-- Under the group hypotheses there is variation outside the group. -/
alias conditional_729_sixth_trit_varies := Torus.Pencil.Arbor.Depth.BranchRay.Horizon.varies

/-- Under the stated hypotheses the counts avoid 55 through 74. -/
alias conditional_729_sixth_trit_gap := Torus.Pencil.Arbor.Depth.BranchRay.Inlet.gap729

/-- With the additional constant trio, the lower bound rises to 711. -/
alias conditional_729_terminal_trio_forces_711 := Torus.Pencil.Arbor.Depth.BranchRay.Isle.exceptional

/-- With a varying first trit, one of two matching rows has at least 216 matches. -/
alias conditional_729_row_pair_forces_216 := Torus.Pencil.Arbor.Depth.AnchorPair.twoHundredSixteen

/-- The binary indicator and the full sequence have the same periods. -/
alias binary_indicator_has_same_periods := Torus.Indicator.indicator_iff

/-- Exhaustive finite test at each width above one. This can be very expensive. -/
alias exhaustive_finite_test_least_period := Torus.closed_all_widths

end Torus.Readers

#check Torus.Readers.width_square_divides_twice_period
#print axioms Torus.Readers.width_square_divides_twice_period
#check Torus.Readers.repeated_odd_primes_strengthen_square_bound
#print axioms Torus.Readers.repeated_odd_primes_strengthen_square_bound
#check Torus.Readers.binary_power_least_period
#print axioms Torus.Readers.binary_power_least_period
#check Torus.Readers.odd_prime_square_period_iff
#print axioms Torus.Readers.odd_prime_square_period_iff
#check Torus.Readers.prime_cube_period_iff
#print axioms Torus.Readers.prime_cube_period_iff
#check Torus.Readers.twice_prime_period_iff
#print axioms Torus.Readers.twice_prime_period_iff
#check Torus.Readers.separated_primes_least_period
#print axioms Torus.Readers.separated_primes_least_period
#check Torus.Readers.large_semiprime_least_period
#print axioms Torus.Readers.large_semiprime_least_period
#check Torus.Readers.least_period_81
#print axioms Torus.Readers.least_period_81
#check Torus.Readers.least_period_243
#print axioms Torus.Readers.least_period_243
#check Torus.Readers.ternary_exponent_lower_bound
#print axioms Torus.Readers.ternary_exponent_lower_bound
#check Torus.Readers.least_period_729_two_candidates
#print axioms Torus.Readers.least_period_729_two_candidates
#check Torus.Readers.smaller_period_729_iff_prefix_exists
#print axioms Torus.Readers.smaller_period_729_iff_prefix_exists
#check Torus.Readers.conditional_729_no_five_common_trits
#print axioms Torus.Readers.conditional_729_no_five_common_trits
#check Torus.Readers.conditional_729_four_trits_force_315
#print axioms Torus.Readers.conditional_729_four_trits_force_315
#check Torus.Readers.conditional_729_constant_group_forces_675
#print axioms Torus.Readers.conditional_729_constant_group_forces_675
#check Torus.Readers.conditional_729_sixth_trit_varies
#print axioms Torus.Readers.conditional_729_sixth_trit_varies
#check Torus.Readers.conditional_729_sixth_trit_gap
#print axioms Torus.Readers.conditional_729_sixth_trit_gap
#check Torus.Readers.conditional_729_terminal_trio_forces_711
#print axioms Torus.Readers.conditional_729_terminal_trio_forces_711
#check Torus.Readers.conditional_729_row_pair_forces_216
#print axioms Torus.Readers.conditional_729_row_pair_forces_216
#check Torus.Readers.binary_indicator_has_same_periods
#print axioms Torus.Readers.binary_indicator_has_same_periods
#check Torus.Readers.exhaustive_finite_test_least_period
#print axioms Torus.Readers.exhaustive_finite_test_least_period
