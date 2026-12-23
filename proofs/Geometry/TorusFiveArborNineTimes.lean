import TorusFiveArborAdvanceSix
import TorusFiveWingExact
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

theorem ternaryLower {A:ℕ} (a:4≤A):2*A+2≤heightIndex 3 A:=by
  by_cases E:A=4
  · rw [E,Wing.tenth]
  by_contra! L
  obtain ⟨z,H⟩:=(feasible_iff (p:=3) (a:=A) (b:=2*A+1) (by omega) (by omega)).mpr (by omega)
  exact noTernarySmall (by omega) H

/-- At every width 3^A from 81 onwards, nine times the square of the width divides each period. -/
theorem nineTimesSquare {A m:ℕ} (a:4≤A) (H:SetPeriod (3^A) m):
    9*(3^A)^2 ∣ m:=by
  have K:= (all_widths (3^A) (one_lt_pow₀ (by decide:1<(3:ℕ)) (by omega : A≠0))).2 m H
  rw [power_index (prime 3) (by omega:0<A)] at K
  rw [mul_comm,←pow_mul,mul_comm A,show (9:ℕ)=3^2 by decide,←pow_add]
  exact dvd_trans (pow_dvd_pow _ (ternaryLower a)) K

theorem twelfth : heightIndex 3 5=12:=by
  have E:=ternaryLower (by decide:4≤5)
  have:=candidates243
  omega

theorem formula243 : exactFormula 243=531441:=by
  rw [show 243=(3:ℕ)^5 by decide,power_index (prime 3) (by decide : 0<5),twelfth]
  decide

theorem candidates729 : heightIndex 3 6=14 ∨ heightIndex 3 6=15:=by
  have E:heightIndex 3 6≤heightIndex 3 4+5:=two_step (p:=3) (a:=4) (by decide) (by decide) (by decide)
  rw [Wing.tenth] at E
  have:=ternaryLower (by decide:4≤6)
  omega

theorem periods729 : exactFormula 729=4782969 ∨ exactFormula 729=14348907:=by
  rw [show 729=(3:ℕ)^6 by decide,power_index (prime 3) (by decide : 0<6)]
  rcases candidates729 with E|E <;> rw [E] <;> decide

theorem criterion729 : exactFormula 729=4782969 ↔ ∃z,Feasible 3 6 14 z:=by
  rw [show 729=(3:ℕ)^6 by decide,power_index (prime 3) (by decide : 0<6),
      feasible_iff (by decide:0<6) (by decide:6≤14)]
  rcases candidates729 with E|E <;> rw [E] <;> decide

#print axioms width243
#print axioms ternaryLower
#print axioms nineTimesSquare
#print axioms twelfth
#print axioms formula243
#print axioms periods729
#print axioms criterion729

end Torus.Pencil.Fuse.Arbor
