import TorusFiveArborPivotCurveValid
namespace Torus
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Chain
open Torus.Pencil Torus.Digits Torus.Tree
variable [Fact p.Prime] {x y l i j:ℕ} {z w:ℕ→ℤ} {s:ZMod p}

namespace Divide
open Torus.Pencil.Arbor.Depth
variable {U V R T X Y:ℤ} {D h c t:ℕ}

namespace Twins
open Examples Torus.Compression.Pivot.Rows

def pick (p x:ℕ):ℕ:=if 2*(x%p)≤p then x%p else x%p+p
def select (p x:ℕ):ℤ:=curve p (pick p x)

omit [Fact p.Prime] in
theorem chosen (p x:ℕ):pick p x%p=x%p:=by unfold pick;split <;>simp

theorem small (p x:ℕ) [Fact p.Prime]:pick p x<p^2:=by
  have:=Nat.mul_le_mul_left p (prime p).two_le
  have:=Nat.mod_lt x (prime p).pos
  rw [pow_two]
  unfold pick
  split <;>omega

theorem congruent (p:ℕ) [Fact p.Prime]:Lip p (select p):=by
  intro j u v A
  by_cases K:j=0
  · simp [K]
  have Q:=mod_nat.mp ((pow_dvd_pow _ (show 1≤j by omega)).trans A)
  simp only [pow_one] at Q
  simp [select,pick,show u%p=v%p from Q]

omit [Fact p.Prime] in
theorem firstDigit (p x:ℕ):select p x≡Examples.sq p x [ZMOD p]:=
  (base _ _).trans (by rw [sq_congr (chosen p x)])

theorem digit (p x:ℕ) [Fact p.Prime]:
    Examples.sq p (pick p x/p)=if 2*(x%p)≤p then 0 else 1:=by
  have G:(1:ℤ)<p:=by exact_mod_cast (prime p).one_lt
  unfold pick
  split <;>simp [Nat.add_div_right _ (prime p).pos,Nat.div_eq_of_lt (Nat.mod_lt x (prime p).pos),
    Examples.sq,Int.emod_eq_of_lt (by decide:0≤(1:ℤ)) G]

theorem short (p:ℕ) [Fact p.Prime]:Short p 1 3 (select p):=by
  intro x hx y hy j J A K
  have Z:j=0:=by omega
  subst j
  have N:x%p≠y%p:=by
    intro W
    apply A.2
    rw [zero_add,pow_one,←Int.modEq_iff_dvd,Int.natCast_modEq_iff]
    exact W
  have B:Examples.sq p x=Examples.sq p y:=sq_iff.mp
    (((firstDigit p y).sub (firstDigit p x)).dvd_iff.mp ((dvd_pow_self _ (by decide:0+3≠0)).trans K))
  have T:=secondDigit (x:=pick p x) (y:=pick p y) K
  have:=twins N B
  rw [digit,digit] at T
  split at T <;>split at T <;>omega

#print axioms short

end Twins

end Divide

end Chain

end Torus
