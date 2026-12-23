import TorusFiveDensityBlock
namespace Torus.Distribution
open Finset
variable {N Y K D d m p q r n t:ℕ} {S T:Finset ℕ}

theorem sq_step (pd:0<d) (N:ℕ) : N/(d+1)^2 + N/(d+1) ≤ N/d := by
  have g : N/(d+1)^2 * (d+1) ≤ N/(d+1) := by
    rw [Nat.le_div_iff_mul_le (by omega),mul_assoc,←sq]
    exact Nat.div_mul_le_self _ _
  apply (Nat.le_div_iff_mul_le pd).mpr
  rw [add_mul]
  have h := Nat.div_mul_le_self N (d+1)
  rw [mul_add,mul_one] at h g
  rw [add_comm]
  exact (Nat.add_le_add_left ((Nat.le_add_right _ _).trans g) _).trans h

theorem sq_sum (pd:0<D) (N t:ℕ) :
    (∑ i∈range t,N/(D+i+1)^2)+N/(D+t)≤N/D := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ,←add_assoc D,add_assoc]
    exact (Nat.add_le_add_left (sq_step (by omega : 0<D+t) N) _).trans ih

def NoSquare (D m:ℕ) := ∀ p:ℕ,D<p → p^2∣m → False

theorem sq_count (pd:0<D) (sub:S⊆upto N) (bad:∀ m∈S, ¬NoSquare D m) :
    D*S.card≤N := by
  let v (i m:ℕ) := if (D+i+1)^2∣m then 1 else 0
  have cost : S.card ≤ ∑ m∈S,∑ i∈range N, v i m := by
    calc
      _ = ∑ _m∈S, 1 := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro m hm
        have B := bad m hm
        unfold NoSquare at B
        push Not at B
        obtain ⟨p,hp,d,_⟩ := B
        obtain ⟨pos,le⟩ := mem_upto.mp (sub hm)
        have small : p≤N := (Nat.le_pow (by decide : 0<2)).trans ((Nat.le_of_dvd pos d).trans le)
        have lt : p-D-1∈range N := mem_range.mpr (by omega)
        apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) lt)
        simp only [v,show D+(p-D-1)+1=p by omega,d,↓reduceIte,le_refl]
  rw [sum_comm] at cost
  have pay : (∑ i∈range N,∑ m∈S, v i m) ≤ ∑ i∈range N, N/(D+i+1)^2 := by
    apply sum_le_sum
    intro i _
    apply le_trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))
    unfold v
    rw [←card_filter,hits]
  have le := (cost.trans pay).trans ((Nat.le_add_right _ _).trans (sq_sum pd N N))
  exact (Nat.mul_le_mul_left D le).trans (Nat.mul_div_le N D)

#print axioms sq_count
end Torus.Distribution
