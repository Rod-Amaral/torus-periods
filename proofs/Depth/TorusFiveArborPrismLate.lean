import TorusFiveArborPrismWait
namespace Torus.Chain.Canopy.Prism
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.PrimeBudget
open scoped Classical
open Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Chain.Canopy.Energy
variable {ι κ : Type} {p a d b k j m n h t : ℕ} {u v : ι} {S : Finset ι}
variable {f : ι → Point}
noncomputable section
variable [Fact p.Prime] {r : ZMod p}
open Torus.Chain.Canopy.Last
variable {z : ℕ → ℤ} {T : Finset ℕ}

def latest (m d : ℕ) (r : ZMod p) (z : ℕ → ℤ) :=
  (range (p^(m+1))).filter fun x => ∃ y < p^(m+1), Full p m d z r x y

theorem alone_wait (H : Feasible p (m+1) n z) (R : r≠0) :
    latest m d r z ⊆ waiting m (m+1) d r z := by
  intro x A
  obtain ⟨X,y,Y,P⟩ := mem_filter.mp A
  refine mem_filter.mpr ⟨X,?_⟩
  intro u U j J D M
  have E : u ≠ y := by
    rintro rfl
    have := exact_unique D P.1
    omega
  exact P.alone H (mem_range.mp X) Y U E (.inl R) ⟨j,by omega,D,M⟩

omit [Fact p.Prime] in
theorem earlier (J : j≤k) : waiting k a d r z ⊆ waiting j a d r z := by
  intro x A
  obtain ⟨X,P⟩ := mem_filter.mp A
  exact mem_filter.mpr ⟨X,fun y Y i I => P y Y i (I.trans_le J)⟩

theorem wait_tail (H : Feasible p (k+m+1) (k+m+1+(k+d+h)+1) z)
    (K : Together p (k+d) z (range (p^(k+m+1)))) (R : r ≠ 0) (J : j ≤ m) :
    (p-1)*j*#(waiting (k+j) (k+m+1) d r z) ≤ (2+h*(p-1))*p^(k+m+1) := by
  rw [mul_assoc]
  apply le_trans _ (wait_sum H K R)
  apply Nat.mul_le_mul_left
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono J)
      (fun _ _ _ => Nat.zero_le _))
  rw [show j*#(waiting (k+j) (k+m+1) d r z) = ∑ _i ∈ range j, #(waiting (k+j) (k+m+1) d r z) by simp]
  apply sum_le_sum
  intro i I
  have := mem_range.mp I
  exact card_le_card (earlier (by omega))

theorem last_share (H : Feasible p (k+m+1) (k+m+1+(k+d+h)+1) z)
    (K : Together p (k+d) z (range (p^(k+m+1)))) (R : r ≠ 0) :
    (p-1)*m*#(latest (k+m) d r z) ≤ (2+h*(p-1))*p^(k+m+1) :=
  (Nat.mul_le_mul_left _ (card_le_card (alone_wait H R))).trans (wait_tail H K R le_rfl)

/-- At any gain d below the common prefix t, the mean time to the first
    occurrence of a direction, measured from the first possible input
    order, is bounded by the unused height plus 2/(p-1). -/
theorem first_appearance (H : Feasible p (m+1) (2*(m+1)+h) z)
    (K : Together p t z (range (p^(m+1)))) (D : d≤t) (L : t≤m) (R : r≠0) :
    (p-1)*(∑ j ∈ range (m-(t-d)), #(waiting (t-d+j+1) (m+1) d r z)) ≤
      (2+(m-t+h)*(p-1))*p^(m+1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' D
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (by omega:k≤m)
  rw [show 2*(k+v+1)+h=k+v+1+(k+d+(k+v-(k+d)+h))+1 by omega] at H
  rw [Nat.add_sub_cancel,Nat.add_sub_cancel_left]
  exact wait_sum H K R

end
end Torus.Chain.Canopy.Prism
