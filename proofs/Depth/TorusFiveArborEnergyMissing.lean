import TorusFiveArborEnergyFirst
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

noncomputable def gaps (p t : ℕ) (U : Finset ℕ) (x : ℕ) :=
  #((range t).filter fun j => ¬branches p j U x)

theorem gaps.up (i : ZMod p) (L : branches p 0 U (put i x)) :
    gaps p (t+1) U (put i x) ≤ gaps p t (descend p t U i) x := by
  rw [gaps,gaps,card_filter,sum_range_succ',ite_eq_right (not_not.mpr L),add_zero,
    card_filter]
  apply sum_le_sum
  intro j _
  by_cases E : branches p j (descend p t U i) x
  · rw [ite_eq_right (not_not.mpr (descend_up i E))]
    exact Nat.zero_le _
  rw [ite_eq_left E]
  split <;> omega

theorem gaps.step (i : ZMod p) :
    gaps p (t+1) U (put i x) ≤ gaps p t (descend p t U i) x + 1 := by
  rw [gaps,gaps,card_filter,sum_range_succ',card_filter]
  apply Nat.add_le_add _ (by split <;>omega)
  apply sum_le_sum
  intro j _
  by_cases E : branches p j (descend p t U i) x
  · rw [ite_eq_right (not_not.mpr (descend_up i E))]
    exact Nat.zero_le _
  rw [ite_eq_left E]
  split <;> omega

theorem losses (R : U ⊆ range (p^t)) (E : ∀ x ∈ U, j ≤ gaps p t U x) :
    p^j * U.card ≤ p^t := by
  induction t generalizing U j with
  | zero =>
    rcases U.eq_empty_or_nonempty with W|⟨x,X⟩
    · simp [W]
    have K := E x X
    simp only [gaps,range_zero,filter_empty,card_empty] at K
    rw [show j=0 by omega,pow_zero,one_mul]
    simpa only [card_range,pow_zero] using card_le_card R
  | succ t ih =>
    by_cases A : ∀ x ∈ U, branches p 0 U x
    · have B (i : ZMod p) : p^j * (descend p t U i).card ≤ p^t := by
        apply ih (filter_subset _ _)
        intro x X
        have H := (mem_filter.mp X).2
        exact (E _ H).trans (gaps.up i (A _ H))
      rw [split_count R,mul_sum]
      apply (sum_le_sum (s:=univ) (fun i _ => B i)).trans
      simp [ZMod.card,pow_succ']
    push Not at A
    obtain ⟨x,_,N⟩ := A
    cases j with
    | zero =>
      rw [pow_zero,one_mul]
      simpa only [card_range] using card_le_card R
    | succ j =>
      let i : ZMod p := x
      have K : U.card = (descend p t U i).card := by
        rw [split_count R]
        apply sum_eq_single_of_mem i (mem_univ i)
        intro l _ B
        apply card_eq_zero.mpr
        apply eq_empty_of_forall_notMem
        intro y Y
        apply N
        refine ⟨put l y,(mem_filter.mp Y).2,by simp,?_⟩
        rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,
          Int.cast_natCast,Int.cast_natCast,put_cast]
        exact Ne.symm B
      have W : p^j * (descend p t U i).card ≤ p^t := by
        apply ih (filter_subset _ _)
        intro y Y
        exact Nat.le_of_succ_le_succ ((E _ (mem_filter.mp Y).2).trans (gaps.step i))
      rw [K,pow_succ',pow_succ' _ t,mul_assoc]
      exact Nat.mul_le_mul_left _ W

theorem sparse_count (R : U ⊆ range (p^t)) (j : ℕ) :
    p^j*(U.filter (fun x => j ≤ gaps p t U x)).card ≤ p^t := by
  let V := U.filter (fun x => j ≤ gaps p t U x)
  have L : V ⊆ U := filter_subset _ _
  apply losses (L.trans R)
  intro x X
  apply le_trans (mem_filter.mp X).2
  apply card_le_card
  intro l W
  obtain ⟨A,B⟩ := mem_filter.mp W
  refine mem_filter.mpr ⟨A,?_⟩
  rintro ⟨y,Y,F⟩
  exact B ⟨y,L Y,F⟩

#print axioms sparse_count
end Torus.Chain.Canopy.Energy
