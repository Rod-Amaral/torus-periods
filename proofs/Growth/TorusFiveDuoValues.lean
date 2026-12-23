import TorusFiveDuoOdd
namespace Torus.Mirror.Spin.Duo
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}

open Torus.Distribution
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
omit [Fact p.Prime] in
theorem width4042 : firstFull 4042=351261926 ∧
    (exactFormula 4042).factorization 43=3 ∧ (exactFormula 4042).factorization 47=3:=by
  let _:Fact (Nat.Prime 47):=⟨by decide⟩
  have a:Nat.Prime 43:=by decide
  have v:=twice_primes (p:=47) a (by decide) le_rfl
  have w:=large_prime (p:=47) a (by decide) le_rfl
  have u:=middle_prime (p:=47) a (by decide) le_rfl (by decide)
  norm_num at v u w
  exact ⟨v,u,w⟩

omit [Fact p.Prime] in
theorem width7654 : firstFull 7654=1259549894 ∧
    (exactFormula 7654).factorization 43=3 ∧ (exactFormula 7654).factorization 89=3:=by
  let _:Fact (Nat.Prime 89):=⟨by decide⟩
  have a:Nat.Prime 43:=by decide
  have v:=twice_primes (p:=89) a (by decide) le_rfl
  have w:=large_prime (p:=89) a (by decide) le_rfl
  have u:=middle_prime (p:=89) a (by decide) le_rfl (by decide)
  norm_num at v u w
  exact ⟨v,u,w⟩

omit [Fact p.Prime] in
theorem width14878 : firstFull 14878=110677442 ∧
    (exactFormula 14878).factorization 173=2:=by
  let _:Fact (Nat.Prime 173):=⟨by decide⟩
  have a:Nat.Prime 43:=by decide
  have v:=twice_primes (p:=173) a (by decide) le_rfl
  have w:=large_prime (p:=173) a (by decide) le_rfl
  norm_num at v w
  exact ⟨v,w⟩

#print axioms width4042
#print axioms width7654
#print axioms width14878

end
end Torus.Mirror.Spin.Duo
