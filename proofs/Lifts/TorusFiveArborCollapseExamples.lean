import TorusFiveArborCollapseAll
import TorusFiveArborNineTimes
import TorusFiveArborCopiesCompressed
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Crossing
variable {u v w g h:ℤ→ℤ} {α β γ:ℤ} {i j l:ι} {S T:Finset ι} {q e:ℕ}

open Genuine

namespace Collapse

open Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.PrimeBudget
variable {h j₀ k₀:ℕ}

open Torus.Pencil

theorem ternary (_hn:0<n) (L:n.factorization 3≤15):10≤allowance n d 3 6:=by
  have E:excess n 3 6≤3:=by unfold excess;simp;omega
  have G:=monotonic Nat.prime_three (by omega:3≤6-excess n 3 6)
  have Z:edge 3 3=10:=by decide
  unfold allowance price
  rw [ite_eq_right (by decide:(3:ℕ)^6≠2)]
  omega

theorem at91125 (hn:0<n) (L:n.factorization 3≤15):Protected 91125 n 13:=by
  apply two_powers (p:=3) (q:=5) (a:=6) (b:=3) (by decide) (by decide)
    (by decide) (by decide) (by decide) hn (by decide) (by decide)
  have A:=ternary (d:=13) hn L
  have B:4≤allowance n 13 5 3:=by
    unfold allowance price
    rw [ite_eq_right (by decide:(5:ℕ)^3≠2)]
    exact le_max_of_le_left (by decide)
  omega

theorem at91125_low (hn:0<n) (L:n.factorization 3≤14):Protected 91125 n 19:=by
  apply two_powers (p:=3) (q:=5) (a:=6) (b:=3) (by decide) (by decide)
    (by decide) (by decide) (by decide) hn (by decide) (by decide)
  have E:excess n 3 6≤2:=by unfold excess;simp;omega
  have G:=monotonic Nat.prime_three (by omega:4≤6-excess n 3 6)
  have Z:edge 3 4=16:=by decide
  unfold allowance price loss
  rw [ite_eq_right (by decide:(3:ℕ)^6≠2),ite_eq_right (by decide:(5:ℕ)^3≠2)]
  omega

theorem populated : ∃(ι:Type) (I:Fintype ι) (f:ι→Point),
    @Fintype.card ι I=182250 ∧ Cap 91125 (3^15*5^12) f:=by
  let _:Fact (Nat.Prime 5):=⟨by decide⟩
  have T:tau (3^6) (3^15)=1458:=by
    apply (power_full_iff Nat.prime_three (by decide:0<6)).mpr
    change heightIndex 3 6≤15
    have:=Torus.Pencil.Fuse.Arbor.candidates729
    omega
  have P:heightIndex 5 3=8:=by
    rw [heightIndex,show (5:ℕ)^3=125 by decide,Torus.Five.width125,
      show 390625=(5:ℕ)^8 by decide,Nat.factorization_pow_self (by decide:Nat.Prime 5)]
  obtain ⟨α,I,g,R,H,_⟩:=(Torus.Projection.Box.Copies.Secant.compressed
    (p:=5) (a:=3) (b:=12) (r:=3^6) (s:=3^15)
    (by decide) (by decide) (by decide) (by decide) (by omega)).mpr
    (by rw [P,T];decide)
  rw [T] at R
  exact ⟨α,I,g,R,H⟩

end Collapse


end Crossing

end Torus.Projection.Energy.Fill
