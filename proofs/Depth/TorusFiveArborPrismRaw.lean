import TorusFiveArborPrismCell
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

def raw (p m : ℕ) (f : ι → Point) (S : Finset ι) :=
  ∑ j ∈ range m, p^(j+1)*pairs p (j+1) f S

theorem raw_pay (p m : ℕ) (f : ι → Point) (S : Finset ι) :
    p * S.card^2 + (p-1)*raw p m f S = p*Energy.mass p m f S := by
  rw [mass_eq,mul_add,raw,mul_sum,mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [pow_succ]
  ring

theorem raw_bound (C : Cap (p^(m+1)) (p^(m+1+h)) f)
    (X : ∀ i j, i ≠ j → ¬ (p:ℤ)^(m+1) ∣ (f j).1-(f i).1)
    (N : S.card = p^(m+1)) :
    (p-1)*raw p m f S ≤ (2+h*(p-1))*S.card^2 := by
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
  have V : raw p m f S + S.card^2 ≤ raw p (m+1) f S := by
    rw [raw,raw,sum_range_succ,sq,←N]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ E) _
  have K := Nat.mul_le_mul_left p (mass_le (S:=S) (prime p) (by omega:0<m+1) C X)
  rw [←raw_pay,mul_left_comm p S.card,Energy.price (prime p) (by omega),←N] at K
  have A := Nat.mul_le_mul_left (p-1) V
  rw [mul_add] at A
  have D : S.card * ((2*p+1+h*(p-1))*S.card) =
      p*S.card^2 + (p-1)*S.card^2 + (2+h*(p-1))*S.card^2 := by
    have := (prime p).pos
    rw [show 2*p+1+h*(p-1)=p+(p-1)+(2+h*(p-1)) by omega]
    ring
  rw [D] at K
  omega

def deficit (j : ℕ) (r : ZMod p) (f : ι → Point) (S : Finset ι) :=
  S.card^2 - p*spent j r f S

theorem deficit_bound (C : Cap (p^(m+1)) (p^(m+1+h)) f)
    (X : ∀ i j, i ≠ j → ¬ (p:ℤ)^(m+1) ∣ (f j).1-(f i).1)
    (N : S.card = p^(m+1)) (r : ZMod p) :
    (p-1)*(∑ j ∈ range m, deficit (j+1) r f S) ≤ (2+h*(p-1))*S.card^2 := by
  apply le_trans _ (raw_bound C X N)
  apply Nat.mul_le_mul_left
  apply sum_le_sum
  intro j _
  exact Nat.sub_le_iff_le_add.mpr (projection _ _ _ _)

end
end Torus.Chain.Canopy.Prism
