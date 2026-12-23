import TorusFiveArborPrismLate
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

theorem slice_raw (C : Cap (p^(m+1)) (p^(m+1+h)) f)
    (X : ∀ i j, i ≠ j → ¬ (p:ℤ)^(m+1) ∣ (f j).1-(f i).1)
    (S : Finset ι) :
    p*S.card^2 + (p-1)*raw p m f S ≤ (p+2+h*(p-1))*p^(m+1)*S.card := by
  have E : S.card ≤ pairs p (m+1) f S := by
    rw [pairs]
    calc
      _ = ∑ _u ∈ S, (1:ℕ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro u U
        have L := single_le_sum (f:=fun v => hit p (m+1) (f u) (f v))
          (fun _ _ => Nat.zero_le _) U
        simpa [hit,Energy.same] using L
  have V : raw p m f S + p^(m+1)*S.card ≤ raw p (m+1) f S := by
    rw [raw,raw,sum_range_succ]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ E) _
  have K := Nat.mul_le_mul_left p (mass_le (S:=S) (prime p) (by omega:0<m+1) C X)
  rw [←raw_pay,mul_left_comm p S.card,Energy.price (prime p) (by omega)] at K
  have A := Nat.mul_le_mul_left (p-1) V
  rw [mul_add] at A
  have D : S.card * ((2*p+1+h*(p-1))*p^(m+1)) =
      (p-1)*(p^(m+1)*S.card) + (p+2+h*(p-1))*p^(m+1)*S.card := by
    have := (prime p).pos
    rw [show 2*p+1+h*(p-1)=(p-1)+(p+2+h*(p-1)) by omega]
    ring
  rw [D] at K
  omega

theorem slice_deficit (C : Cap (p^(m+1)) (p^(m+1+h)) f)
    (X : ∀ i j, i ≠ j → ¬ (p:ℤ)^(m+1) ∣ (f j).1-(f i).1) (r : ZMod p) (S : Finset ι) :
    p*S.card^2 + (p-1)*(∑ j ∈ range m, deficit (j+1) r f S) ≤
      (p+2+h*(p-1))*p^(m+1)*S.card := by
  apply le_trans _ (slice_raw C X S)
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  apply sum_le_sum
  intro j _
  exact Nat.sub_le_iff_le_add.mpr (projection _ _ _ _)

def inside (T : Finset ℕ) (j d : ℕ) (r : ZMod p) (z : ℕ → ℤ) :=
  ∑ x ∈ T, ∑ y ∈ T, wt j d r ((y:ℤ)-x) (z y-z x)

theorem spent_slice (K : Together p d z T) (j : ℕ) (r : ZMod p) :
    spent j r (chart p d z T) univ = inside T j d r z := by
  rw [spent,inside,←sum_attach T]
  simp only [twice,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm,←sum_attach T]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro i _
  by_cases B : contact i r (chart p d z T) x y
  · rw [ite_eq_left B,mul_one,ite_eq_left ((chart_contact K x y).mp B)]
  rw [ite_eq_right B,mul_zero,ite_eq_right (mt (chart_contact K x y).mpr B)]


theorem slice (H : Feasible p (m+1) (m+1+(d+h)+1) z)
    (L : T ⊆ range (p^(m+1))) (K : Together p d z T) (r : ZMod p) :
    p*T.card^2 + (p-1)*(∑ j ∈ range m, (T.card^2-p*inside T (j+1) d r z)) ≤
      (p+2+h*(p-1))*p^(m+1)*T.card := by
  have X : ∀ i j : ↥T, i ≠ j →
      ¬ (p:ℤ)^(m+1) ∣ (patch p d z j).1-(patch p d z i).1 := by
    intro i j I D
    apply I
    change (p:ℤ)^(m+1) ∣ (j.val:ℤ)-i.val at D
    rw [←Int.natCast_pow,←Int.modEq_iff_dvd,Int.natCast_modEq_iff] at D
    exact Subtype.ext (D.eq_of_lt_of_lt (mem_range.mp (L i.2)) (mem_range.mp (L j.2)))
  have A := slice_deficit (f:=chart p d z T) (K.rectangle H L) X r univ
  simpa only [deficit,card_univ,Fintype.card_coe,spent_slice K] using A


omit [Fact p.Prime] in
theorem inside_mono (J : j≤k) : inside T j d r z ≤ inside T k d r z :=
  sum_le_sum fun _ _ => sum_le_sum fun _ _ => wt_monotone J _ _

theorem early_mass (H : Feasible p (m+1) (m+1+(d+h)+1) z)
    (L : T ⊆ range (p^(m+1))) (K : Together p d z T) (r : ZMod p) (J : j ≤ m) :
    (p+j*(p-1))*T.card^2 ≤
      (p+2+h*(p-1))*p^(m+1)*T.card + p*j*(p-1)*inside T j d r z := by
  let f := fun i => T.card^2-p*inside T (i+1) d r z
  have B : j*(T.card^2-p*inside T j d r z) ≤ ∑ i ∈ range m, f i := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono J)
      (fun _ _ _ => Nat.zero_le _))
    let q := T.card^2-p*inside T j d r z
    rw [show j*(T.card^2-p*inside T j d r z) = ∑ _i ∈ range j, q by simp [q]]
    apply sum_le_sum
    intro i I
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (inside_mono (mem_range.mp I))) _
  have E := (Nat.add_le_add_left (Nat.mul_le_mul_left (p-1) B) (p*T.card^2)).trans (slice H L K r)
  calc
    _ = p*T.card^2 + (p-1)*(j*T.card^2) := by ring
    _ ≤ p*T.card^2 + (p-1)*(j*(T.card^2-p*inside T j d r z + p*inside T j d r z)) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))) _
    _ = (p*T.card^2 + (p-1)*(j*(T.card^2-p*inside T j d r z))) +
        p*j*(p-1)*inside T j d r z := by ring
    _ ≤ _ := Nat.add_le_add_right E _

end
end Torus.Chain.Canopy.Prism
