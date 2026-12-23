import TorusFiveHoleShield
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

abbrev Policy (p:ℕ) := ℕ → ℕ → ZMod p → ℕ

/-- At each input the amount available to the graph may only depend
on the output digits strictly below the direction in question. -/
structure Account (p a b k:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (C:Policy p) : Prop where
  local_eq : ∀ {d x y:ℕ}, (p:ℤ)^d ∣ z y-z x → ∀r, C x d r = C y d r
  valid : ∀ {x:ℕ}, x<p^a → ∀ {d:ℕ} {r:ZMod p}, (d,r)∈Allowed p (b+1) →
    load a d r z x ≤ C x d r ∧ C x d r ≤ p^(a-1)
  total : ∀ {x:ℕ}, x<p^a →
    ∑ w∈Allowed p (b+1),C x w.1 w.2 ≤ (a*(p-1)+k)*p^(a-1)

def bank (p a:ℕ) : Policy p := fun _ _ _=>p^(a-1)

theorem start (ha:0<a) (H:Feasible p a (a+b+1) z) (W:(b+1)*(p-1)+1≤a*(p-1)+k) :
    Account p a b k z (bank p a):=by
  obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero ha.ne'
  refine ⟨fun _ _=>rfl,?_,?_⟩
  · intro x hx d r mer
    refine ⟨?_,le_rfl⟩
    obtain ⟨lt,side⟩:=allowed_iff.mp mer
    rcases side with nr|eq
    · exact load_any H.free hx nr
    exact top_limit H.free (by omega) hx r
  intro x _
  simp only [bank,sum_const,smul_eq_mul,allowed_size (Nat.succ_pos b)]
  exact Nat.mul_le_mul_right _ W

theorem crossing (z:ℕ→ℤ) (i:ZMod p) (a b x:ℕ) :
    (p-1)*p^a ≤ ∑w∈Allowed p (b+1),cross a w.1 w.2 z i x:=by
  unfold cross
  rw [sum_comm]
  apply le_trans _ (sum_le_sum_of_subset (erase_subset i (univ:Finset (ZMod p))))
  have e:(p-1)*p^a=∑_∈univ.erase i,p^a:=by
    simp [card_erase_of_mem,ZMod.card]
  rw [e]
  apply sum_le_sum
  intro l hl
  have ne: l≠i:=(mem_erase.mp hl).1
  rw [sum_comm]
  calc
    p^a=∑_∈range (p^a),1:=by simp
    _ ≤ _:=by
      apply sum_le_sum
      intro y _
      have h:Exact p 0 ((put l y:ℤ)-put i x):=by
        rw [Exact,pow_zero,pow_one]
        refine ⟨one_dvd _,?_⟩
        rw [← Int.modEq_iff_dvd,Int.natCast_modEq_iff]
        intro he
        have g : (put i x:ZMod p)=put l y:=(ZMod.natCast_eq_natCast_iff _ _ _).mpr he
        rw [put_cast,put_cast] at g
        exact ne g.symm
      obtain ⟨w,hw,hm⟩:=some_class h
        (show (p:ℤ)^0 ∣ z (put l y)-z (put i x) by simp) b
      apply le_trans _ (single_le_sum (fun _ _=>Nat.zero_le _) hw)
      rw [ite_eq_left ⟨ne,hm⟩]

#print axioms start
#print axioms crossing

end Torus.Pencil.Arbor
