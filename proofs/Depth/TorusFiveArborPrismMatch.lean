import TorusFiveArborPrismTrim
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

omit [Fact p.Prime] in
theorem empty (V : Avoid j d z r T) (B : k≤j) : inside T k d r z = 0 := by
  apply sum_eq_zero
  intro x X
  apply sum_eq_zero
  intro y Y
  apply sum_eq_zero
  intro i I
  exact ite_eq_right fun M => V _ X _ Y ⟨i,(mem_range.mp I).trans_le B,M⟩

theorem independence (H : Feasible p (m+1) (m+1+(d+h)+1) z)
    (L : T ⊆ range (p^(m+1))) (K : Together p d z T) (V : Avoid j d z r T) (D : j ≤ m) :
    (p+j*(p-1))*T.card ≤ (p+1+h*(p-1))*p^(m+1)+p^(j+1) := by
  by_cases Z : T.card = 0
  · simp [Z]
  have A := trimmed H L K r D
  have B (i) (I : i ∈ range j) : T.card^2-p*inside T (i+1) d r z = T.card^2 := by
    rw [empty V (mem_range.mp I),mul_zero,Nat.sub_zero]
  rw [sum_congr rfl B,sum_const,card_range,smul_eq_mul] at A
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero Z)
  apply le_trans _ A
  exact le_of_eq (by ring)

theorem early_pairs (H : Feasible p (m+1) (m+1+(d+h)+1) z)
    (L : T ⊆ range (p^(m+1))) (K : Together p d z T) (r : ZMod p) (D : j ≤ m)
    (V : (p+1+h*(p-1))*p^(m+1)+p^(j+1) < (p+j*(p-1))*(b+1))
    (W : 2*k+b ≤ T.card+1) : Pairs (meets j d z r) T k := by
  apply pairing (fun _ => noSelf) _ W
  intro U Y B
  by_contra! A
  exact V.not_ge ((Nat.mul_le_mul_left _ B).trans
    (independence H (Y.trans L) (K.sub Y) A D))

theorem all_orders (H : Feasible p (m+1) (m+1+(d+h)+1) z)
    (K : Together p d z (range (p^(m+1)))) (r : ZMod p) (D : j ≤ m)
    (V : 2*k*(p+j*(p-1))+(p+1+h*(p-1))*p^(m+1)+p^(j+1) <
      (p+j*(p-1))*(p^(m+1)+2)) : Pairs (meets j d z r) (range (p^(m+1))) k := by
  have A : 2*k < p^(m+1)+2 := by
    by_contra! E
    have := Nat.mul_le_mul_right (p+j*(p-1)) E
    rw [mul_comm (p^(m+1)+2)] at this
    omega
  apply early_pairs (b:=p^(m+1)+1-2*k) H (Subset.refl _) K r D
  · have E : p^(m+1)+2=p^(m+1)+1-2*k+1+2*k := by omega
    rw [E,mul_add (p+j*(p-1)) _ (2*k),mul_comm _ (2*k)] at V
    omega
  rw [card_range]
  omega


theorem test729 (H : Feasible 3 6 14 z) (K : Together 3 5 z (range 729)) (r : ZMod 3) :
    Pairs (meets 4 5 z r) (range 729) 89 ∧
    Pairs (meets 5 5 z r) (range 729) 113 := by
  exact ⟨all_orders (m:=5) (d:=5) (h:=2) H K r (by decide) (by decide),
    all_orders (m:=5) (d:=5) (h:=2) H K r (by decide) (by decide)⟩

theorem subset729 (H : Feasible 3 6 14 z) (L : T ⊆ range 729) (K : Together 3 5 z T)
    (B : 648 ≤ T.card) (r : ZMod 3) : Pairs (meets 4 5 z r) T 48 :=
  early_pairs (m:=5) (d:=5) (h:=2) (b:=552) H L K r (by decide) (by decide) (by omega)

end
end Torus.Chain.Canopy.Prism
