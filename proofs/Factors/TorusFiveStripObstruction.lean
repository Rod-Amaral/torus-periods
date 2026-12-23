import TorusFiveStripCount
namespace Torus.Strips
open Finset
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

def Gap (q p : ℕ) :=
  q*q*(q-1)+3*p*p < (q-2)*p*(q-1)

theorem Grid.small (h : Grid q p f) (lt : q<p) (near : p<2*q) :
    ¬Gap q p := by
  obtain ⟨V,u,z,large,all⟩ := h.large lt near
  have a : Family f V u z := all
  have lower : (q-2)*p*(q-1)≤q*q*(q-1)+(sparse p f V).card*(q-1) := by
    rw [←add_mul]
    exact Nat.mul_le_mul_right _ (large.trans (a.many_sparse h))
  have b : (sparse p f V).card*(q-1)+p*((q-2)*p) ≤ p*p*(q+1) :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left p large) _).trans (a.budget h)
  have e : p*p*(q+1)=3*p*p+p*((q-2)*p) := by
    have d := Nat.sub_add_cancel h.left.le
    symm
    linear_combination (p^2)*d
  rw [e] at b
  exact not_lt.mpr (lower.trans (Nat.add_le_add_left (Nat.le_of_add_le_add_right b) _))

theorem below (odd : 2<q) (lt : q<p) (near : p<2*q) (gap : Gap q p) :
    tau (q*p) (q^2*p^2) < 2*(q*p) := by
  apply lt_of_le_of_ne (tau_bound _ _)
  intro e
  have hp := Tree.prime p
  have hq := Tree.prime q
  have ex := tau_spec (Nat.mul_pos hq.pos hp.pos) (Nat.mul_pos (Nat.pow_pos hq.pos (n:=2))
    (Nat.pow_pos hp.pos (n:=2)))
  rw [e] at ex
  obtain ⟨g,cap⟩ := ex
  have co := (Nat.coprime_primes hq hp).mpr lt.ne
  have c := co.mul_right (co.pow_right 2)
  have board : Grid q p g := by
    refine ⟨odd,odd.trans lt,Fintype.card_fin _,?_⟩
    intro i j k ij ik jk L R
    exact cap i j k ij ik jk ((Torus.split (c.mul_left (c.pow_left 2)) _ _ _).mpr ⟨L,R⟩)
  exact board.small lt near gap

#print axioms below
end Torus.Strips
