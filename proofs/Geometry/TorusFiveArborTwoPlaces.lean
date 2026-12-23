import TorusFiveArborExclude
import TorusFiveTailFour
import TorusFiveVoteDelay
import TorusFiveWeaveSteps
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

/-- Index the digits from zero at the least significant digit. -/
def changesAt (A d:ℕ) (z:ℕ→ℤ):Prop :=
  Prefix 3 A d z ∧ ¬Prefix 3 A (d+1) z

theorem twoPlaces {A:ℕ} (a:5≤A) (H:Feasible 3 A (2*A+1) z):
    changesAt A (A-4) z ∨ changesAt A (A-3) z:=by
  by_cases E:Prefix 3 A (A-3) z
  · exact .inr ⟨E,by rw [show A-3+1=A-2 by omega];exact noLongPrefix a H⟩
  exact .inl ⟨Trio.Deeper.last_four H,by rwa [show A-4+1=A-3 by omega]⟩

theorem candidates243 : heightIndex 3 5=11 ∨ heightIndex 3 5=12:=by
  have E:heightIndex 3 5≤heightIndex 3 3+5:=two_step (p:=3) (a:=3) (by decide) (by decide) (by decide)
  rw [Trio.three_cost] at E
  have L:=odd_index (p:=3) (a:=5) (by decide) (by decide)
  omega

theorem criterion243 :
    exactFormula 243=177147 ↔
      ∃z,Feasible 3 5 11 z ∧ (changesAt 5 1 z ∨ changesAt 5 2 z):=by
  rw [show 243=(3:ℕ)^5 by decide,power_index (prime 3) (by decide:0<5)]
  have Q:=feasible_iff (p:=3) (by decide:0<5) (by decide:5≤11)
  constructor
  · intro E
    rcases candidates243 with L|L
    · obtain ⟨z,H⟩:=Q.mpr L.le
      exact ⟨z,H,twoPlaces (by decide:5≤5) H⟩
    rw [L] at E
    contradiction
  rintro ⟨z,H,_⟩
  have L:=Q.mp ⟨z,H⟩
  rw [show heightIndex 3 5=11 by have:=candidates243;omega]
  decide

theorem width243_of_two (U:∀z,Feasible 3 5 11 z → changesAt 5 1 z → False)
    (V:∀z,Feasible 3 5 11 z → changesAt 5 2 z → False):
    IsLeast {M | SetPeriod 243 M} 531441 ∧ ∀ M, SetPeriod 243 M → 531441 ∣ M:=by
  have N:exactFormula 243≠177147:=by
    intro E
    obtain ⟨z,H,Q|Q⟩:=criterion243.mp E
    · exact U z H Q
    exact V z H Q
  have W:exactFormula 243=531441:=by
    rw [show 243=(3:ℕ)^5 by decide,power_index (prime 3) (by decide:0<5)] at N ⊢
    rcases candidates243 with L|L
    · rw [L] at N;contradiction
    rw [L];decide
  rw [←W]
  exact all_widths 243 (by decide)

#print axioms twoPlaces
#print axioms criterion243
#print axioms width243_of_two

end Torus.Pencil.Fuse.Arbor
