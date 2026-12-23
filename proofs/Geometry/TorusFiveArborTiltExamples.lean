import TorusFiveArborTiltDense
import TorusFiveArborNineTimes
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

open Torus.Pencil Torus.Pencil.Fuse.Arbor

/-- Missing the required power of three costs at least two points per
    complementary column, at every width with this primary factor. -/
theorem nineGap (ha:4≤a) (hr:0<r) (co:r.Coprime 3) (hn:0<n)
    (miss:¬9*(3^a)^2∣n):
    tau (r*3^a) n+2*r≤2*(r*3^a):=by
  apply missingBlock (by decide:Nat.Prime 3) (by omega:0<a) hr co hn
  have E:1<3^a:=Nat.one_lt_pow (by omega:a≠0) (by decide)
  exact fun H=>miss ((nineTimesSquare ha ((all_widths _ E).1.1)).trans H)

theorem oneShort729 {n:ℕ} (hn:0<n):
    HasSet 729 n 1457 ↔ exactFormula 729∣n:=by
  exact nearFullPeriod (a:=6) (by decide:Nat.Prime 3) (by decide) hn

theorem limit729 :
    (HasSet 729 4782969 1457 ↔ exactFormula 729=4782969) ∧
    (¬HasSet 729 4782969 1457 → tau 729 4782969≤1456):=by
  have T:=oneShort729 (by decide:0<4782969)
  constructor
  · rw [T]
    rcases periods729 with P|P <;> rw [P] <;> decide
  intro L
  have P:=(powerGap (by decide:Nat.Prime 3) (by decide:0<6) (by decide:0<4782969)).1
  change 1458≤tau 729 4782969+1 ↔ exactFormula 729∣4782969 at P
  have:=mt P.mp (mt T.mpr L)
  omega

#print axioms nineGap
#print axioms limit729

end Torus.Projection
