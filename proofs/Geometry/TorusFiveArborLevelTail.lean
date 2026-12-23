import TorusFiveArborLevelAllTwo
import TorusFiveArborLevelApply
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

theorem shortBase (odd:2<p) (multi:1<a) (short:a≤3 ∨ (p≠5 ∧ a≤5)):
    heightIndex p a≤2*a+2:=by
  have sq : heightIndex p 2=5 := by
    rw [heightIndex,formula_odd_square p (prime p) odd, (prime p).factorization_pow]
    simp
  have cube : heightIndex p 3=(if p=5 then 8 else 7) := by
    rw [heightIndex,formula_all_prime_cubes (prime p),Nat.factorization_pow_self (prime p),
      cubeExponent,ite_eq_right odd.ne']
  by_cases two:a=2
  · rw [two,sq];decide
  by_cases three:a=3
  · rw [three,cube];split <;> decide
  obtain ⟨ne,T⟩:=short.resolve_left (by omega)
  rw [ite_eq_right ne] at cube
  rcases show a=4 ∨ a=5 by omega with E|E
  · have U:heightIndex p 4≤heightIndex p 2+5:=two_step (by decide:0<2) odd ne
    rw [E];omega
  have U:heightIndex p 5≤heightIndex p 3+5:=two_step (by decide:0<3) odd ne
  rw [E];omega

/-- All levels with 2 or 3 digits left. Also 4 or 5 when p differs from 5. -/
theorem halfTail (odd:2<p) (N:s≠0) (room:D<B) (H:Feasible p (B+1) n z)
    (tight:n≤heightIndex p (B+1-D)+2*D)
    (short:B+1-D≤3 ∨ (p≠5 ∧ B+1-D≤5)):
    ∃x<p^(B+1),p^B≤2*load (B+1) D s z x:=by
  apply halfAllTwo odd N room H _ tight
  have:=shortBase odd (by omega:1<B+1-D) short
  omega

/-- The lower candidate for any power of three starting at 81. -/
theorem ternaryLevels {s:ZMod 3} (N:s≠0) (room:D+4≤B+1) (H:Feasible 3 (B+1) n z)
    (low:n≤2*(B+1)+2):
    ∃x<3^(B+1),3^B≤2*load (B+1) D s z x:=by
  apply halfAllTwo (by decide) N (by omega) H low
  have :=Fuse.Arbor.ternaryLower (show 4≤B+1-D by omega)
  omega

#print axioms halfTail
#print axioms ternaryLevels

end Depth

end Torus.Pencil.Arbor
