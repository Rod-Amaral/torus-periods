import TorusFiveArborRadixSign
namespace Torus.Compression.Sums
open Finset
open scoped Classical Pointwise
variable {p a b c k t q h r m n d:ℕ} [Fact p.Prime]
variable {A B C:Finset (Word p k)} {x y z v:Word p k} {i j:Fin k} {α β γ:ZMod p}

namespace Radix
variable {x₀ y₀ z₀ t₀:ℤ}

theorem compare (A:0<a):
    Rounded p k (units p h a) b c ↔
      cost p k ((a-1)/p^h)+cost p k (b-1)+cost p k (c-1)<limit p k:=by
  change cut p k (units p h a-1) (b-1) (c-1) ↔ _
  rw [(signs _ _ _ _).2.2,gap,units_sub A,sub_neg]

theorem plain :
    Rounded p k a b c ↔ cost p k (a-1)+cost p k (b-1)+cost p k (c-1)<limit p k:=by
  change cut p k (a-1) (b-1) (c-1) ↔ _
  rw [(signs _ _ _ _).2.2,gap,sub_neg]

theorem strict (k:ℕ):StrictMono (cost p k):=by
  induction k with
  | zero=>intro i j L;simpa [cost] using L
  | succ k ih=>
    intro i j L
    rw [cost,cost]
    have V:=Nat.div_le_div_right (c:=p) L.le
    have X:=Nat.mod_lt i (Fact.out:p.Prime).pos
    have Y:=Nat.mod_lt j (Fact.out:p.Prime).pos
    rcases V.eq_or_lt with E|E
    · have R:=Nat.div_add_mod i p
      rw [E] at R
      have:=Nat.div_add_mod j p
      rw [E]
      omega
    have K:=ih E
    have S:=mul_le_mul_of_nonneg_left (show cost p k (i/p)+1≤cost p k (j/p) by omega)
      (show 0≤2*(p:ℤ) by positivity)
    rw [mul_add,mul_one] at S
    omega

#print axioms compare
#print axioms strict

end Radix

end Torus.Compression.Sums
