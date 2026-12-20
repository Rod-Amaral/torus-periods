import TorusPencilSlopes

/-! No lower bound on local slope usage is needed. -/
namespace Torus.Pencil
open Finset Torus.Tree
variable {p a : ℕ} [Fact p.Prime] {z : ℕ → ℤ}

def Limited (p a : ℕ) [Fact p.Prime] (z : ℕ → ℤ) :=
  ∀ x < p^a, ∀ r ∈ units p, load a 0 r z x ≤ p^(a-1)

theorem sub_limit (hz : Lip p z) (cap : Limited p (a+2) z) (i : ZMod p) :
    Limited p (a+1) (child z i) := by
  intro x hx r hr
  have he := cap _ (put_lt i hx) r hr
  rw [unit_step hz, show a+2-1=a+1 by omega, pow_succ' _ a] at he
  rw [Nat.add_sub_cancel]
  exact Nat.le_of_mul_le_mul_left ((Nat.le_add_left _ _).trans he) (prime p).pos

theorem injective (hz : Lip p z) (cap : Limited p (a+1) z) (i : ZMod p) :
    Set.InjOn (slope (root p z) i) ↑(outside (root p z) i) := by
  intro j hj k hk he
  let r := slope (root p z) i j
  have h0 := Nat.pow_pos (prime p).pos (n:=a)
  have hc := cap _ (put_lt i h0) r (mem_units.mpr (slope_ne hj))
  rw [unit_step hz,Nat.add_sub_cancel] at hc
  have ub : (rays (root p z) i r).card ≤ 1 := by
    apply Nat.le_of_mul_le_mul_right _ h0
    rw [one_mul]
    exact (Nat.le_add_right _ _).trans hc
  refine card_le_one.mp ub j ?_ k ?_
  · rw [ray_mem (fun e : j = i => (mem_filter.mp hj).2 (e ▸ rfl))]
  · rw [ray_mem (fun e : k = i => (mem_filter.mp hk).2 (e ▸ rfl))]
    exact he.symm

/-- If a slope is never fully used at any anchor, all unit slopes are unused. -/
theorem spare (hz : Lip p z) (cap : Limited p (a+1) z)
    {r : ZMod p} (hr : r ≠ 0)
    (room : ∀ x < p^(a+1), load (a+1) 0 r z x < p^a) : Quiet p (a+1) z := by
  induction a generalizing z <;>
    have inactive : ¬Active (root p z) := by
      intro act
      obtain ⟨i,j,hj,he⟩ := all_slopes act (injective hz cap) hr
      have mem : j ∈ rays (root p z) i r :=
        (ray_mem (fun e : j = i => (mem_filter.mp hj).2 (e ▸ rfl))).mpr he
      have lt := room _ (put_lt i (Nat.pow_pos (prime p).pos))
      rw [unit_step hz] at lt
      exact lt.not_ge ((Nat.le_mul_of_pos_left _ (card_pos.mpr ⟨j,mem⟩)).trans
        (Nat.le_add_right _ _))
  case zero => exact all_quiet hz inactive (fun _ => zero_quiet p _)
  case succ a ih =>
    apply all_quiet hz inactive
    intro i
    apply ih (hz.sub i) (sub_limit hz cap i)
    intro x hx
    have lt := room _ (put_lt i hx)
    rw [unit_step hz,pow_succ' _ a] at lt
    exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.le_add_left _ _) lt)

theorem descend (hz : Lip p z) (cap : Limited p (a+1) z)
    (act : Active (root p z)) (i : ZMod p) : Quiet p a (child z i) := by
  cases a with
  | zero => exact zero_quiet p _
  | succ a =>
    obtain ⟨j,hj⟩ : (outside (root p z) i).Nonempty := by
      obtain ⟨u,v,ne⟩ := act
      by_cases e : root p z u = root p z i
      · exact ⟨v,mem_filter.mpr ⟨mem_univ _,fun hv => ne (e.trans hv.symm)⟩⟩
      exact ⟨u,mem_filter.mpr ⟨mem_univ _,e⟩⟩
    let r := slope (root p z) i j
    have hr : r ≠ 0 := slope_ne hj
    have mem : j ∈ rays (root p z) i r :=
      (ray_mem (fun e : j = i => (mem_filter.mp hj).2 (e ▸ rfl))).mpr rfl
    apply spare (hz.sub i) (sub_limit hz cap i) hr
    intro x hx
    have upper := cap _ (put_lt i hx) r (mem_units.mpr hr)
    rw [unit_step hz,show a+1+1-1=a+1 by omega] at upper
    have lower := Nat.le_mul_of_pos_left (p^(a+1)) (card_pos.mpr ⟨j,mem⟩)
    have := Nat.pow_pos (prime p).pos (n:=a)
    have hp := (prime p).pos
    have zero := (mul_eq_zero.mp (show p * load (a+1) 0 r (child z i) x = 0 by omega)).resolve_left hp.ne'
    omega

#print axioms spare
#print axioms descend
end Torus.Pencil
