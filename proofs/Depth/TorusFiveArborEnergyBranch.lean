import TorusFiveArborEnergyShare
namespace Torus.Chain.Canopy.Energy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.PrimeBudget
open scoped Classical
open Torus.Compression.Pivot.Majority.Rays.Fan
variable {ι : Type} {p a d b k j m n h t : ℕ} {u v : ι}
variable {f : ι → Point}
variable {S U : Finset ℕ} {x y r g c : ℕ} {z : ℕ → ℤ}
variable [Fact p.Prime] {s : ZMod p}
open Torus.Pencil.Arbor.Depth.Orders
open Torus.Pencil.Arbor.Depth Torus.Chain.Divide Jump

/-- The order j occurs as an input difference from x within U. -/
def branches (p j : ℕ) (U : Finset ℕ) (x : ℕ) :=
  ∃ y ∈ U, Exact p j ((y:ℤ)-x)

def rich (p t : ℕ) (U : Finset ℕ) (x : ℕ) :=
  ∀ j < t, branches p j U x

def descend (p t : ℕ) (U : Finset ℕ) (i : ZMod p) :=
  (range (p^t)).filter (fun x => put i x ∈ U)

theorem split_count (R : U ⊆ range (p^(t+1))) :
    U.card = ∑ i : ZMod p, (descend p t U i).card := by
  let f := fun x => if x ∈ U then (1:ℕ) else 0
  have K : U = (range (p^(t+1))).filter (fun x => x ∈ U) := by
    ext x; exact ⟨fun X => mem_filter.mpr ⟨R X,X⟩,fun X => (mem_filter.mp X).2⟩
  have A : U.card = ∑ x ∈ range (p^(t+1)), f x := by
    exact (congrArg Finset.card K).trans (card_filter _ _)
  rw [A,sum_digits]
  simp only [descend,card_filter,f]

theorem descend_up (i : ZMod p) (A : branches p j (descend p t U i) x) :
    branches p (j+1) U (put i x) := by
  obtain ⟨y,Y,E⟩ := A
  refine ⟨put i y,(mem_filter.mp Y).2,?_⟩
  rw [dx]
  exact ⟨by rw [pow_succ'];exact mul_dvd_mul_left _ E.1,
    by rw [pow_succ' _ (j+1),Int.mul_dvd_mul_iff_left
        (Int.natCast_ne_zero.mpr (prime p).ne_zero)];exact E.2⟩

theorem sparse (R : U ⊆ range (p^t)) (E : ∀ x ∈ U, ¬rich p t U x) :
    p * U.card ≤ p^t := by
  induction t generalizing U with
  | zero =>
    have K : U = ∅ := eq_empty_of_forall_notMem (fun x X => E x X (by intro j J;omega))
    simp [K]
  | succ t ih =>
    by_cases A : ∀ x ∈ U, branches p 0 U x
    · have B (i : ZMod p) : p * (descend p t U i).card ≤ p^t := by
        apply ih (filter_subset _ _)
        intro x X W
        have H := (mem_filter.mp X).2
        apply E _ H
        rintro (_|j) J
        · exact A _ H
        exact descend_up i (W j (by omega))
      rw [split_count R,mul_sum]
      apply (sum_le_sum (s:=univ) (fun i _ => B i)).trans
      simp [ZMod.card,pow_succ']
    push Not at A
    obtain ⟨x,_,N⟩ := A
    have B : U.card ≤ #(range (p^t)) := by
      apply card_le_card_of_injOn (fun u => u/p)
      · intro u W
        change u / p ∈ range (p^t)
        rw [mem_range,Nat.div_lt_iff_lt_mul (prime p).pos,←pow_succ]
        exact mem_range.mp (R W)
      have V (y) (Y : y ∈ U) : x % p = y % p := by
        have L : (p:ℤ) ∣ (y:ℤ)-x := by
          by_contra D
          exact N ⟨y,Y,by simp [Exact,D]⟩
        exact Nat.modEq_iff_dvd.mpr L
      intro u W v J F
      change u / p = v / p at F
      exact (Nat.mod_add_div u p).symm.trans (by rw [F,←V u W,V v J,Nat.mod_add_div])
    rw [card_range] at B
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ B

theorem count_rich (R : U ⊆ range (p^t)) :
    p*U.card ≤ p^t + p*(U.filter (rich p t U)).card := by
  let W := U.filter (fun x => ¬rich p t U x)
  have L : W ⊆ U := filter_subset _ _
  have K : p * W.card ≤ p^t := by
    apply sparse (L.trans R)
    intro x X A
    apply (mem_filter.mp X).2
    intro j J
    obtain ⟨y,Y,E⟩ := A j J
    exact ⟨y,L Y,E⟩
  have F : W.card + (U.filter (rich p t U)).card = U.card :=
    by rw [add_comm]; exact card_filter_add_card_filter_not _
  rw [←F,mul_add]
  exact Nat.add_le_add_right K _

#print axioms count_rich
end Torus.Chain.Canopy.Energy
