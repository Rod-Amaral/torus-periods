import TorusResults

/-! Small executable examples. These are demonstrations, independent of the proofs.
Use verify.ps1 first to compile the imports, then run verify.ps1 -Examples.
The full inclusion-exclusion sum is exponential in the number of modular rows. -/

#check Torus.closed_all_widths
#check Torus.period_iff_formula_dvd
#check Torus.period_square
#check Torus.one_no_period

-- Coincident upper and lower bounds. Both arithmetic formulas are fast here.
#eval [2,3,4,5,7,8,11,13,16,17,19,23,29,31,32,64,128,256,512,1024].map
  fun m => (m, Torus.detFormula m, Torus.exactFormula m)

-- Small nonempty inclusion-exclusion sums.
#eval Torus.minorCount 2 2 3
#eval Torus.Sieve.count 2 2 3
#eval Torus.Sieve.count 2 1 3
#eval Torus.Sieve.count 3 3 3

-- Use the proved specializations instead of expanding a large sum.
#check Torus.formula58
#check Torus.formula669
#check Torus.odd_square_iff
#check Torus.width9
#check Torus.width25
#check Torus.width49
#check Torus.odd_power_divisor
#check Torus.seven_period
#check Torus.width343_iff
#check Torus.block_period
#check Torus.prime_cube_iff
#check Torus.prime_cube_exponent
#check Torus.width1331

-- All prime cubes and prime powers times a larger prime.
#check Torus.all_prime_cubes_iff
#check Torus.all_prime_cubes_least
#check Torus.Short.width27_iff
#check Torus.Five.width125_iff
#check Torus.Five.not_period
#check Torus.period_coprime_dvd
#check Torus.period_sandwich
#check Torus.Tall.label_capacity
#check Torus.Linear.period_iff
#check Torus.Linear.cube_product_iff
#check Torus.Linear.width31375
#check Torus.Linear.width78875

-- Every prime at width 2p, and examples in the improved mixed range.
#check Torus.twice_prime_iff
#check Torus.twice_prime_least
#eval [2,3,5,7,11,13,17,19,23,29,31,37].map fun p => (2*p, Torus.twicePeriod p)
#check Torus.binary_prime_iff
#check Torus.mixed_primes_odd
#check Torus.mixed_all_large
#check Torus.mixed_squares_seven
#check Torus.width68
#check Torus.width184
#check Torus.width123
#check Torus.width369
#check Torus.width4949
#check Torus.power_step
#check Torus.power_four_cases
