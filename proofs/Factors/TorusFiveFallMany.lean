import TorusFiveFallAnchor
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p

theorem Feasible.few_exceptions (h : Feasible p (a+1) n z) (odd:2<p) :
    ∑ x∈range (p^(a+1)), exception p a z x ≤ p^a := by
  induction a generalizing z with
  | zero =>
    by_cases act : Active (root p z)
    · exact h.active_count odd act
    have q := all_quiet h.lip act (fun i => zero_quiet p (child z i))
    rw [sum_eq_zero]
    · omega
    intro x hx
    simp [exception,q.load_eq (mem_range.mp hx)]
  | succ a ih =>
    by_cases act : Active (root p z)
    · exact h.active_count odd act
    have v (i:F) : outside (root p z) i=∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun j hj => act ⟨j,i,(mem_filter.mp hj).2⟩
    have eq (i:F) (x:ℕ) : exception p (a+1) z (put i x) = exception p a (child z i) x := by
      unfold exception
      rw [use_step h.lip,v,card_empty,zero_mul,zero_add,pow_succ',mul_left_comm (p-2)]
      simp only [Nat.mul_lt_mul_left (prime p).pos]
    rw [sum_digits]
    apply le_trans (sum_le_sum (g:=fun _ => p^a) ?_)
    · simp [ZMod.card,pow_succ']
    intro i _
    simp_rw [eq]
    exact ih ((h.raise_height (Nat.le_succ n)).restrict i)

noncomputable def anchors (p a:ℕ) [Fact p.Prime] (z:ℕ→ℤ) :=
  (range (p^(a+1))).filter fun x => useU p (a+1) z x ≤ (p-2)*p^a

theorem Feasible.many (h : Feasible p (a+1) n z) (odd:2<p) :
    (p-1)*p^a ≤ (anchors p a z).card := by
  have b := h.few_exceptions odd
  simp only [exception,sum_boole,Nat.cast_id] at b
  have s := card_filter_add_card_filter_not (s:=range (p^(a+1)))
    (fun x => (p-2)*p^a < useU p (a+1) z x)
  simp only [not_lt,card_range] at s
  conv at s => rhs; rw [pow_succ']
  unfold anchors
  rw [Nat.sub_mul,one_mul]
  omega

theorem Feasible.all_cuts (h : Feasible p (a+1) n z) (odd:2<p) {x:ℕ}
    (good : x∈anchors p a z) {b:ℕ} (pos:0<b) (le:b≤a+1) :
    p^a ≤ longLoad p (a+1) b z x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  obtain ⟨hx,small⟩ := mem_filter.mp good
  change p^a ≤ longLoad p (a+1) (k+1) z x
  have b := h.long_lower le (mem_range.mp hx)
  rw [show p-1=p-2+1 by omega,add_mul,one_mul] at b
  omega

#print axioms Feasible.many
#print axioms Feasible.all_cuts
end Torus.Pencil
