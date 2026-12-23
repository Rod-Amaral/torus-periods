import TorusFiveChordSecond
import TorusFiveChordJump
namespace Torus.Chord
open Polynomial Finset
open scoped Classical
variable {p a b k t n m : ℕ} [Fact p.Prime]
noncomputable section
local notation "F" => ZMod p
local notation "P" => Polynomial (ZMod p)
open Torus.Stack Torus.Strips Torus.Distribution
variable {a b c d r p q n:ℕ} {l:List ℕ}

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000



private theorem check_small_divisors (m n:ℕ) (large : 2≤m) (sq : m<n*n)
    (test : (List.range n).all (fun d => decide (d<2 ∨ m%d≠0))=true) : m.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨large,?_⟩
  intro d hd hm dvd
  have t := List.all_eq_true.mp test d (List.mem_range.mpr (hm.trans_lt (Nat.sqrt_lt.mpr sq)))
  exact (of_decide_eq_true t).resolve_left (by omega) (Nat.mod_eq_zero_of_dvd dvd)




theorem million_prime : Nat.Prime 1000003 :=
  check_small_divisors _ 1001 (by decide) (by decide) (by decide)

theorem just_below : Nat.Prime 6000011 :=
  check_small_divisors _ 2450 (by decide) (by decide) (by decide)

theorem just_above : Nat.Prime 6000023 :=
  check_small_divisors _ 2450 (by decide) (by decide) (by decide)

theorem first_three : firstFull 3 = 9 := by
  apply (mandatory_prime (by decide:Nat.Prime 3) (by decide)).first (by decide)
    (by decide) |>.mpr
  let _ : Fact (Nat.Prime 3):=⟨by decide⟩
  exact prime_full (by decide:2<3)

theorem crossing :
    (exactFormula 18000087000099).factorization 6000011=3 ∧
    (exactFormula 18000123000207).factorization 6000023=2 ∧
    (exactFormula 18000087000099).factorization 1000003=3 ∧
    (exactFormula 18000123000207).factorization 1000003=3 := by
  rw [show 18000087000099=3*1000003*6000011 by decide,
    show 18000123000207=3*1000003*6000023 by decide]
  have b:=two_large (by decide:1<3) million_prime just_below (by decide)
    (by rw [first_three];decide)
  have a:=two_large (by decide:1<3) million_prime just_above (by decide)
    (by rw [first_three];decide)
  have t:=second (by decide:0<3) million_prime just_below (by decide) (by decide) (by decide)
  have w:=second (by decide:0<3) million_prime just_above (by decide) (by decide) (by decide)
  exact ⟨b.trans (by decide),a.trans (by decide),t,w⟩

theorem jump :
    324003132011133017226009801<firstFull 18000087000099 ∧
    firstFull 18000123000207=324004428022581050922042849 := by
  have t:=late_pair (by decide:1<3) million_prime just_below (by decide) (by decide) (by decide)
    (k:=9) (by decide) (by decide)
  have w:=early_pair (by decide:1<3) million_prime just_above (by decide) (by decide) (by decide)
  rw [first_three] at w
  rw [show 18000087000099=3*1000003*6000011 by decide,
    show 18000123000207=3*1000003*6000023 by decide,
    show 324003132011133017226009801=9*(1000003*6000011)^2 by decide,
    show 324004428022581050922042849=9*(1000003*6000023)^2 by decide]
  exact ⟨t,w⟩

#print axioms jump
#print axioms crossing
end
end Torus.Chord
