import TorusFiveFallMany
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p

noncomputable def links (p a b:ℕ) (z:ℕ→ℤ) (x:ℕ) :=
  (range (p^a)).filter fun y:ℕ =>
    ∃ j∈range b, Exact p j ((y:ℤ)-x) ∧ (p:ℤ)^(j+b) ∣ z y-z x

theorem long_upper (b x:ℕ) (z:ℕ→ℤ) (a:ℕ) :
    longLoad p a (b+1) z x ≤ (links p a (b+1) z x).card * p^b := by
  let R (y:ℕ) := longWeight p (b+1) ((y:ℤ)-x) (z y-z x)
  have incl : links p a (b+1) z x ⊆ range (p^a) := filter_subset _ _
  have eq : ∑ y∈links p a (b+1) z x, R y=longLoad p a (b+1) z x := by
    refine sum_subset incl ?_
    intro y hy n
    apply sum_eq_zero
    intro j hj
    exact ite_eq_right (fun v => n (mem_filter.mpr ⟨hy,j,hj,v⟩))
  rw [←eq]
  apply le_trans (sum_le_sum (g:=fun _ => p^b) ?_)
  · simp
  intro y hy
  obtain ⟨j,hj,e,d⟩ := (mem_filter.mp hy).2
  unfold R longWeight
  rw [sum_eq_single_of_mem j hj (fun k _ ne => ite_eq_right
    (fun h => ne (exact_unique h.1 e))),ite_eq_left ⟨e,d⟩]
  exact Nat.pow_le_pow_right (prime p).pos (Nat.le_of_lt_succ (mem_range.mp hj))

theorem Feasible.simultaneous (h : Feasible p (a+1) n z) (odd:2<p) :
    ∃ S : Finset ℕ, S ⊆ range (p^(a+1)) ∧ (p-1)*p^a ≤ S.card ∧
      ∀ x∈S, ∀ b, 0<b → b≤a+1 →
      p^(a+1-b)≤(links p (a+1) b z x).card := by
  refine ⟨anchors p a z,filter_subset _ _,h.many odd,?_⟩
  intro x hx b pos le
  have l := h.all_cuts odd hx pos le
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (prime p).pos (n:=k))
  rw [←pow_add,show a+1-(k+1)+k=a by omega]
  exact l.trans (long_upper k x z (a+1))

#print axioms Feasible.simultaneous
end Torus.Pencil
