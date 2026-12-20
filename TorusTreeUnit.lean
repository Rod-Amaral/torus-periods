import TorusTreeWeight

/-! No path can spend nonzero slope classes at two different levels. -/
namespace Torus.Tree
open Finset Square
variable {p a : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {s : Finset (ZMod p)}
def units (p : ℕ) [Fact p.Prime] := (univ : Finset (ZMod p)).erase 0

@[simp] theorem mem_units {r : ZMod p} : r ∈ units p ↔ r ≠ 0 := by simp [units]

theorem units_card (p : ℕ) [Fact p.Prime] : (units p).card = p-1 := by
  simp [units,ZMod.card]

def useU (p a : ℕ) [Fact p.Prime] (z : ℕ → ℤ) (x : ℕ) :=
  ∑ r ∈ units p, load a 0 r z x

def Active (f : ZMod p → ZMod p) := ∃ i j, f i ≠ f j

def Quiet (p a : ℕ) [Fact p.Prime] (z : ℕ → ℤ) :=
  ∀ x < p^a, ∀ r ∈ units p, load a 0 r z x = 0

structure Tight (a : ℕ) (z : ℕ → ℤ) (s : Finset (ZMod p)) : Prop where
  lip : Lip p z
  nz : 0 ∉ s
  cap : ∀ x < p^a, ∀ r ∈ units p, load a 0 r z x ≤ if r ∈ s then p^(a-1) else 0
  low : ∀ x < p^a, s.card * p^(a-1) ≤ useU p a z x + p^(a-1)

theorem ray_mem {f : ZMod p → ZMod p} {i j r : ZMod p} (ne : j ≠ i) :
    j ∈ rays f i r ↔ slope f i j = r := by
  simp only [rays,mem_filter,mem_univ,true_and,and_iff_right ne,shear_slope ne]

theorem ray_total (f : ZMod p → ZMod p) (i : ZMod p) :
    ∑ r ∈ units p, (rays f i r).card = (outside f i).card := by
  unfold rays outside
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases ne : j = i
  · simp [ne]
  have h : slope f i j ≠ 0 ↔ f j ≠ f i := by
    simp [slope,div_eq_zero_iff,sub_eq_zero,ne]
  simp only [and_iff_right (show j ≠ i from ne),shear_slope ne]
  rw [sum_ite_eq]
  simp only [mem_units,h]

theorem use_step (hz : Lip p z) (a x : ℕ) (i : ZMod p) :
    useU p (a+1) z (put i x) =
    (outside (root p z) i).card * p^a + p * useU p a (child z i) x := by
  unfold useU
  simp_rw [unit_step hz]
  rw [sum_add_distrib,← sum_mul,← mul_sum,ray_total]

theorem one_ray (h : Tight (a+1) z s) (i : ZMod p) {r : ZMod p} (hr : r ≠ 0) :
    (rays (root p z) i r).card ≤ if r ∈ s then 1 else 0 := by
  have pos := Nat.pow_pos (prime p).pos (n:=a)
  have he := h.cap (put i 0) (put_lt i pos) r (mem_units.mpr hr)
  rw [unit_step h.lip,Nat.add_sub_cancel] at he
  apply Nat.le_of_mul_le_mul_right _ pos
  split <;> simp only [*,↓reduceIte,one_mul,zero_mul] at he ⊢ <;> omega

def remaining (s : Finset (ZMod p)) (f : ZMod p → ZMod p) (i : ZMod p) :=
  s.filter fun r => (rays f i r).card = 0

theorem rem_size (h : Tight (a+1) z s) (i : ZMod p) :
    (remaining s (root p z) i).card + (outside (root p z) i).card = s.card := by
  have le : s ⊆ units p := fun r hr => mem_units.mpr (fun e => h.nz (e ▸ hr))
  rw [← ray_total,remaining,card_filter]
  have eq : ∑ r ∈ s, (rays (root p z) i r).card =
      ∑ r ∈ units p, (rays (root p z) i r).card := by
    apply sum_subset le
    intro r hr hn
    have := one_ray h i (mem_units.mp hr)
    rw [ite_eq_right hn] at this
    omega
  rw [← eq,← sum_add_distrib]
  apply Eq.trans _ (show (∑ _r ∈ s, (1:ℕ)) = s.card by simp)
  apply sum_congr rfl
  intro r hr
  have := one_ray h i (mem_units.mp (le hr))
  rw [ite_eq_left hr] at this
  split <;> omega

theorem Tight.sub (h : Tight (a+2) z s) (i : ZMod p) :
    Tight (a+1) (child z i) (remaining s (root p z) i) := by
  refine ⟨Lip.sub h.lip i, fun e => h.nz (mem_filter.mp e).1,?_,?_⟩
  · intro x hx r hr
    have le := h.cap (put i x) (put_lt i hx) r hr
    rw [unit_step h.lip,show a+2-1=a+1 by omega, pow_succ' _ a] at le
    rw [Nat.add_sub_cancel]
    simp only [remaining,mem_filter]
    apply Nat.le_of_mul_le_mul_left _ (prime p).pos
    by_cases rs : r ∈ s
    · rw [ite_eq_left rs] at le
      by_cases rz : (rays (root p z) i r).card = 0
      · rw [ite_eq_left ⟨rs,rz⟩]
        omega
      · have ge := Nat.le_mul_of_pos_left (p*p^a) (Nat.pos_of_ne_zero rz)
        rw [ite_eq_right (fun e => rz e.2),mul_zero]
        omega
    · rw [ite_eq_right rs] at le
      rw [ite_eq_right (fun e => rs e.1),mul_zero]
      omega
  · intro x hx
    have le := h.low (put i x) (put_lt i hx)
    rw [use_step h.lip,show a+2-1=a+1 by omega,← rem_size h i,add_mul,pow_succ' _ a] at le
    rw [Nat.add_sub_cancel]
    apply Nat.le_of_mul_le_mul_left _ (prime p).pos
    rw [mul_add,mul_left_comm p _ (p^a)]
    omega

theorem Quiet.load_eq (h : Quiet p a z) {x : ℕ} (hx : x < p^a) : useU p a z x = 0 :=
  sum_eq_zero fun r hr => h _ hx r hr

theorem all_quiet (hz : Lip p z) (inactive : ¬Active (root p z))
    (q : ∀ i : ZMod p, Quiet p a (child z i)) : Quiet p (a+1) z := by
  intro u hu r hr
  have hx : u/p < p^a := by rw [Nat.div_lt_iff_lt_mul (prime p).pos, ← pow_succ]; exact hu
  suffices h : useU p (a+1) z u = 0 from
    Nat.eq_zero_of_le_zero ((single_le_sum (f:=fun r => load (a+1) 0 r z u)
      (fun _ _ => Nat.zero_le _) hr).trans h.le)
  have he : outside (root p z) (u:ZMod p) = ∅ :=
    filter_eq_empty_iff.mpr (fun l _ hn => inactive ⟨l,_,hn⟩)
  have h := use_step hz a (u/p) (u : ZMod p)
  rw [put_self,he,card_empty,(q _).load_eq hx,zero_mul,mul_zero,add_zero] at h
  exact h

theorem slope_ne {f : ZMod p → ZMod p} {i j : ZMod p} (h : j ∈ outside f i) :
    slope f i j ≠ 0 := by
  have ne := (mem_filter.mp h).2
  exact div_ne_zero (sub_ne_zero.mpr ne) (sub_ne_zero.mpr (fun e => ne (e ▸ rfl)))

theorem terminal_node (h : Tight (a+1) z s) (act : Active (root p z))
    (q : ∀ i : ZMod p, Quiet p a (child z i)) :
    s.card = p-1 ∧ ∀ i, (part (root p z) i).card ≤ 2 := by
  apply terminal _ _ h.nz act
  · intro i
    have pos := Nat.pow_pos (prime p).pos (n:=a)
    have le := h.low _ (put_lt i pos)
    rw [use_step h.lip,Nat.add_sub_cancel,(q _).load_eq pos,mul_zero,add_zero,← Nat.succ_mul] at le
    exact Nat.le_of_mul_le_mul_right le pos
  · intro i j hj
    have ne := slope_ne (show j ∈ outside (root p z) i from hj)
    have ub := one_ray h i ne
    have mem : j ∈ rays (root p z) i (slope (root p z) i j) :=
      (ray_mem (i:=i) (j:=j) (f:=root p z) (fun e => (mem_filter.mp hj).2 (e ▸ rfl))).mpr rfl
    change slope (root p z) i j ∈ s
    by_contra hn
    rw [ite_eq_right hn] at ub
    exact (card_pos.mpr ⟨j,mem⟩).not_ge ub
  · intro i j hj k hk he
    have ub := one_ray h i (slope_ne (show j ∈ outside (root p z) i from hj))
    refine card_le_one.mp (ub.trans (by split <;> decide)) j ?_ k ?_
    · rw [ray_mem (fun e : j = i => (mem_filter.mp hj).2 (e ▸ rfl))]
    · rw [ray_mem (fun e : k = i => (mem_filter.mp hk).2 (e ▸ rfl))]
      exact he.symm

theorem zero_quiet (p : ℕ) [Fact p.Prime] (z : ℕ → ℤ) : Quiet p 0 z := by
  intro x hx r hr
  simp [load,wt]

theorem restricted (h : Tight (a+1) z s) (lt : s.card < p-1) : Quiet p (a+1) z := by
  induction a generalizing z s with
  | zero =>
    have q := fun i : ZMod p => zero_quiet p (child z i)
    exact all_quiet h.lip (fun act => lt.ne (terminal_node h act q).1) q
  | succ a ih =>
    have q (i : ZMod p) := ih (h.sub i)
      ((card_filter_le _ _).trans_lt lt)
    exact all_quiet h.lip (fun act => lt.ne (terminal_node h act q).1) q

theorem below_active (h : Tight (a+1) z s) (act : Active (root p z)) :
    ∀ i : ZMod p, Quiet p a (child z i) := by
  cases a with
  | zero => exact fun _ => zero_quiet p _
  | succ a =>
    intro i
    have pos : 0 < (outside (root p z) i).card := by
      obtain ⟨u,v,ne⟩ := act
      by_cases e : root p z u = root p z i
      · exact card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,fun hv => ne (e.trans hv.symm)⟩⟩
      exact card_pos.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,e⟩⟩
    have le : s ⊆ units p := fun r hr => mem_units.mpr (fun e => h.nz (e ▸ hr))
    have c := card_le_card le
    rw [units_card] at c
    have := rem_size h i
    exact restricted (h.sub i) (by omega)

theorem node_arc (h : Tight (a+1) z s) (act : Active (root p z)) (t i : ZMod p) :
    (part (shear (root p z) t) i).card ≤ 2 := by
  by_cases e : t = 0
  · rw [e,show shear (root p z) 0 = root p z by ext x; simp [shear]]
    exact (terminal_node h act (below_active h act)).2 i
  have eq : rays (root p z) i t = (part (shear (root p z) t) i).erase i := by
    ext x; simp [rays]
  have c := one_ray h i e
  have d := card_erase_add_one (show i ∈ part (shear (root p z) t) i from mem_part.mpr rfl)
  rw [← eq] at d
  split at c <;> omega

theorem Quiet.inactive (hz : Lip p z) (q : Quiet p (a+1) z) : ¬Active (root p z) := by
  rintro ⟨i,j,hij⟩
  have pos := Nat.pow_pos (prime p).pos (n:=a)
  have ex : 0 < (outside (root p z) j).card :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hij⟩⟩
  have h := q.load_eq (put_lt j pos)
  rw [use_step hz] at h
  have := Nat.mul_pos ex pos
  omega

theorem Quiet.sub (hz : Lip p z) (q : Quiet p (a+1) z) (i : ZMod p) :
    Quiet p a (child z i) := by
  intro x hx r hr
  have h := q _ (put_lt i hx) r hr
  rw [unit_step hz] at h
  exact (mul_eq_zero.mp (Nat.eq_zero_of_le_zero (by omega :
    p * load a 0 r (child z i) x ≤ 0))).resolve_left (prime p).ne_zero

theorem Tight.inactive_child (h : Tight (a+2) z (units p)) (hn : ¬Active (root p z))
    (i : ZMod p) : Tight (a+1) (child z i) (units p) := by
  have he : outside (root p z) i = ∅ :=
    filter_eq_empty_iff.mpr (fun l _ hl => hn ⟨l,i,hl⟩)
  have e := rem_size h i
  rw [he,card_empty,add_zero] at e
  have eq := eq_of_subset_of_card_le (show remaining (units p) (root p z) i ⊆ units p from
    filter_subset _ _) e.ge
  exact eq ▸ h.sub i

#print axioms below_active

end Torus.Tree
