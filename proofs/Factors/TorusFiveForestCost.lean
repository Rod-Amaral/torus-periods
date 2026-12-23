import TorusFiveForestTree
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d s t k x y:ℕ} {f:ℕ→ZMod p} {A i l r:ZMod p}

def massAbove (p b s a:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (x:ℕ) :=
  ∑ w∈Allowed p (b+1),load a (s+w.1) w.2 z x

def Linked (p a s:ℕ) (z:ℕ→ℤ) (f:ℕ→ZMod p) (A:ZMod p) :=
  ∀ x<p^a, ∀ y<p^a, f x=A → f y=A → (p:ℤ)^s ∣ z y-z x

theorem linked_class (li:l≠i) {c:ℤ} (e:(p:ℤ)^s ∣ c) (b x y:ℕ) :
    ∃ w∈Allowed p (b+1),matchAt p (s+w.1) 0 w.2 ((put l y:ℤ)-put i x) c := by
  obtain ⟨k,rfl⟩ := e
  have he : Exact p 0 ((put l y:ℤ)-put i x) := by
    rw [Exact,pow_zero,pow_one]
    refine ⟨one_dvd _,?_⟩
    rw [←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
    simpa only [Int.cast_natCast,put_cast] using li.symm
  obtain ⟨w,hw,g⟩ := some_class he (Z:=k) (by simp) b
  refine ⟨w,hw,?_⟩
  rw [matchAt,show 0+1+(s+w.1)=s+(0+1+w.1) by omega,pow_add _ s (0+1+w.1),pow_add _ s w.1,
    mul_assoc,mul_assoc]
  rw [matchAt,mul_assoc] at g
  exact Int.ModEq.mul_left' g

theorem group_total (a:ℕ) (f:ℕ→F) (A:F) :
    groupSize p (a+1) f A=∑ i:F, groupSize p a (f ∘ put i) A := by
  unfold groupSize
  simp only [card_filter]
  rw [sum_digits];rfl

theorem Linked.sum_cross (u:Linked p (a+1) s z f A) (hx:x<p^a)
    (e:f (put i x)=A) (b:ℕ) :
    groupSize p (a+1) f A ≤
    (∑ w∈Allowed p (b+1),cross a (s+w.1) w.2 z i x)+groupSize p a (f ∘ put i) A := by
  rw [group_total,←sum_erase_add _ _ (mem_univ i)]
  apply Nat.add_le_add_right
  unfold cross
  rw [sum_comm]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (erase_subset i univ)
    (fun _ _ _ => Nat.zero_le _))
  apply sum_le_sum
  intro l hl
  have li := (mem_erase.mp hl).1
  rw [groupSize,card_filter,sum_comm (s:=Allowed p (b+1))]
  apply sum_le_sum
  intro y hy
  split
  next v =>
    obtain ⟨w,hw,g⟩ := linked_class li (u _ (put_lt i hx) _ (put_lt l (mem_range.mp hy)) e v) b x y
    refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) hw)
    rw [ite_eq_left ⟨li,g⟩]
  exact Nat.zero_le _

theorem Linked.bill (u:Linked p (a+1) s z f A) (lip:Lip p z) (hx:x<p^a)
    (e:f (put i x)=A) (b:ℕ) :
    groupSize p (a+1) f A+p*massAbove p b s a (child z i) x ≤
      massAbove p b s (a+1) z (put i x)+groupSize p a (f ∘ put i) A := by
  unfold massAbove
  simp only [load_step lip,sum_add_distrib,←mul_sum]
  have := u.sum_cross hx e b
  omega

#print axioms Linked.bill
end Torus.Pencil
