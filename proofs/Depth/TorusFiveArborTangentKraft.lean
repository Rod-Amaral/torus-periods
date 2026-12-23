import TorusFiveArborTangentHeightBound
namespace Torus.Chain.Canopy.Tangent
open Finset Torus.Tree
open scoped Classical
variable {p a t j m k s n : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {U V : Finset (ZMod p)} {x y i : ZMod p} {f : ZMod p → ZMod p}
variable {A : Finset (ZMod p × ZMod p)}
noncomputable section
open Torus.Chain.Canopy.Last Torus.Pencil Torus.Square
variable {G : ℕ → ZMod p → ZMod p} {u v : ℕ} {r b : ZMod p}
variable {z : ℕ → ℤ} {d : ℕ} {w : ℕ × ZMod p}
variable {W : Finset (ℕ × ZMod p)}
open Torus.Chain.Canopy.Energy Torus.Pencil.Arbor.Depth
variable {S : Finset ℕ} {l c : ℕ}

theorem partition_sum (R : S ⊆ range (p^(t+1))) (q : ℕ → ℕ) :
    ∑ x ∈ S, q x = ∑ i : F, ∑ x ∈ descend p t S i, q (put i x) := by
  let f := fun x => if x ∈ S then q x else 0
  have K : S = (range (p^(t+1))).filter (fun x => x ∈ S) := by
    ext x; exact ⟨fun X => mem_filter.mpr ⟨R X,X⟩,fun X => (mem_filter.mp X).2⟩
  have A : (∑ x ∈ S, q x) = ∑ x ∈ range (p^(t+1)), f x := by unfold f; rw [←sum_filter,←K]
  rw [A,sum_digits]
  simp only [Energy.descend,sum_filter,f]

/-- Every missing order multiplies the weight of the leaf by p. -/
theorem kraft (R : S ⊆ range (p^t)) :
    ∑ x ∈ S, p^(gaps p t S x) ≤ p^t := by
  induction t generalizing S with
  | zero =>
    simpa [gaps] using card_le_card R
  | succ t ih =>
    rw [partition_sum R]
    by_cases A : ∀ x ∈ S, branches p 0 S x
    · have C (i : F) : ∑ x ∈ descend p t S i, p^(gaps p (t+1) S (put i x)) ≤ p^t := by
        apply le_trans _ (ih (S:=descend p t S i) (filter_subset _ _))
        exact sum_le_sum fun x X => Nat.pow_le_pow_right (prime p).pos
          (gaps.up i (A _ (mem_filter.mp X).2))
      apply (sum_le_sum (s:=univ) (fun i _ => C i)).trans
      simp [ZMod.card,pow_succ']
    push Not at A
    obtain ⟨x,_,N⟩ := A
    let i : F := x
    rw [sum_eq_single_of_mem i (mem_univ i),pow_succ']
    · apply le_trans _ (Nat.mul_le_mul_left p (ih (S:=descend p t S i) (filter_subset _ _)))
      rw [mul_sum]
      apply sum_le_sum
      intro y _
      rw [←pow_succ']
      exact Nat.pow_le_pow_right (prime p).pos (gaps.step i)
    intro l _ B
    have Z : descend p t S l = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y Y
      apply N
      refine ⟨put l y,(mem_filter.mp Y).2,by simp,?_⟩
      rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,
        Int.cast_natCast,Int.cast_natCast,put_cast]
      exact Ne.symm B
    rw [Z,sum_empty]


theorem price_missing (R : S ⊆ range (p^t)) (q : ℕ) :
    S.card + (p^q-1)*(S.filter (fun x => q ≤ gaps p t S x)).card ≤ p^t := by
  apply le_trans _ (kraft R)
  have B (x : ℕ) : 1 + (if q ≤ gaps p t S x then p^q-1 else 0) ≤ p^(gaps p t S x) := by
    have := Nat.pow_pos (prime p).pos (n:=gaps p t S x)
    split
    · rename_i H
      have := Nat.pow_le_pow_right (prime p).pos H
      omega
    omega
  have K := sum_le_sum (s:=S) (fun x _ => B x)
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,
      smul_eq_mul,smul_eq_mul,mul_one,mul_comm _ (p^q-1)] at K
  exact K

theorem price_rich (R : S ⊆ range (p^t)) :
    (p-1)*S.card + (S.card) ≤ p^t + (p-1)*(S.filter (rich p t S)).card := by
  have E := price_missing R 1
  have B (x : ℕ) : 1 ≤ gaps p t S x ↔ ¬rich p t S x := by
    rw [gaps,show (1:ℕ)=Nat.succ 0 by rfl,Nat.succ_le_iff,card_pos,filter_nonempty_iff]
    simp [rich]
  simp only [pow_one,B] at E
  have T := Nat.mul_add (p-1) (S.filter (rich p t S)).card
    (S.filter (fun x => ¬rich p t S x)).card
  rw [card_filter_add_card_filter_not] at T
  omega

end
end Torus.Chain.Canopy.Tangent
