import TorusFiveArborTrailBlocks
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

open Torus.Compression.Pivot.Majority.Rays.Fan

variable {r:ZMod p}


def meets (m d:ℕ) (z:ℕ→ℤ) (r:ZMod p) (x y:ℕ) :=
  ∃j<m,Exact p j ((y:ℤ)-x) ∧ matchAt p d j r ((y:ℤ)-x) (z y-z x)

def Avoid (m d:ℕ) (z:ℕ→ℤ) (r:ZMod p) (S:Finset ℕ) :=
  ∀x∈S,∀y∈S,¬meets m d z r x y

omit [Fact p.Prime] in
theorem noSelf : ¬meets m d z r x x := by
  rintro ⟨j,_,E,_⟩
  exact E.2 (by simp)

omit [Fact p.Prime] in
theorem Avoid.shift (A:Avoid m d z r S) : Safe p m d (translate p d r z) S := by
  intro x X y Y j J E D
  apply A x X y Y
  refine ⟨j,J,E,?_⟩
  rw [matchAt,Int.modEq_iff_dvd,show j+1+d=j+d+1 by omega,←dvd_neg]
  unfold translate at D
  convert D using 1
  ring

omit [Fact p.Prime] in
theorem Together.shift (K:Together p d z S) (r:ZMod p) :
    Together p d (translate p d r z) S := by
  intro x X y Y
  unfold translate
  rw [sub_sub_sub_comm,←mul_sub,mul_assoc]
  exact dvd_sub (K _ X _ Y) (dvd_mul_right _ _)

theorem required (H:Feasible p m (m+d+1) z) (L:S⊆range (p^m)) (K:Together p d z S)
    (r:ZMod p) (B:t<S.card) (V:p^m<S.card-1+bill p m t) :
    ∃x∈S,∃y∈S,meets m d z r x y := by
  by_contra! R
  exact V.not_ge (toll (Torus.Chain.shear H r) L (Avoid.shift R) (K.shift r) B)

theorem all729 (H:Feasible 3 6 14 z) (L:S⊆range 729) (K:Together 3 7 z S)
    (B:216<S.card) (r:ZMod 3) : ∃x∈S,∃y∈S,meets 6 7 z r x y := by
  by_contra! R
  exact B.not_ge (sevenTwoNine (Torus.Chain.shear (d:=7) H r) L (Avoid.shift R) (K.shift r))

theorem all243 (H:Feasible 3 5 12 z) (L:S⊆range 243) (K:Together 3 6 z S)
    (B:81<S.card) (r:ZMod 3) : ∃x∈S,∃y∈S,meets 5 6 z r x y := by
  by_contra! R
  exact B.not_ge (twoFourThree (Torus.Chain.shear (d:=6) H r) L (Avoid.shift R) (K.shift r))

end Torus.Chain.Canopy
