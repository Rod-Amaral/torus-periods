import TorusFiveWaveWindow
namespace Torus.Bridge

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem check_small_divisors (m n:ℕ) (large : 2≤m) (sq : m<n*n)
    (test : (List.range n).all (fun d => decide (d<2 ∨ m%d≠0))=true) : m.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨large,?_⟩
  intro d hd hm dvd
  have t := List.all_eq_true.mp test d (List.mem_range.mpr (hm.trans_lt (Nat.sqrt_lt.mpr sq)))
  exact (of_decide_eq_true t).resolve_left (by omega) (Nat.mod_eq_zero_of_dvd dvd)

theorem width370289021 : IsLeast {M | SetPeriod 370289021 M} 1372099388444896379087 ∧
    ∀ M, SetPeriod 370289021 M → 1372099388444896379087 ∣ M :=
  beyond_least (q:=10007) (p:=37003)
    (check_small_divisors _ 101 (by decide) (by decide) (by decide))
    (check_small_divisors _ 193 (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)

theorem width2300009900009 :
    IsLeast {M | SetPeriod 2300009900009 M} 5290061410276030596430615600243 ∧
    ∀ M, SetPeriod 2300009900009 M → 5290061410276030596430615600243 ∣ M :=
  beyond_least (q:=1000003) (p:=2300003)
    (check_small_divisors _ 1001 (by decide) (by decide) (by decide))
    (check_small_divisors _ 1517 (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)

#print axioms width370289021
#print axioms width2300009900009
end Torus.Bridge
