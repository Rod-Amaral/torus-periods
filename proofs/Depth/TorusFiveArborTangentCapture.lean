import TorusFiveArborTangentShell
namespace Torus.Chain.Canopy.Tangent
open Finset Torus.Tree
open scoped Classical
variable {p a t j m k s n : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {U V : Finset (ZMod p)} {x y i : ZMod p} {f : ZMod p → ZMod p}
variable {A : Finset (ZMod p × ZMod p)}
noncomputable section
open Torus.Chain.Canopy.Last Torus.Pencil Torus.Square
variable {G : ℕ → ZMod p → ZMod p} {u v : ℕ} {r b : ZMod p}
variable {z : ℕ → ℤ} {d : ℕ} {w : ℕ × ZMod p}
variable {W : Finset (ℕ × ZMod p)}
open Torus.Chain.Canopy.Energy Torus.Chain.Divide Torus.Pencil.Arbor.Depth
variable {S : Finset ℕ} {l c : ℕ}

variable {D T : Finset ℕ} {h : ℕ}

theorem capture (A : T ⊆ range (p^m)) (R : S ⊆ range (p^m)) (L : p^m ≤ l*T.card)
    (E : (h+1)*l*p*(p^m-S.card) ≤ h*(p-1)*p^m) :
    p^m ≤ (h+1)*l*(T ∩ S.filter (rich p m S)).card := by
  let V := S.filter (rich p m S)
  have Q : T.card + V.card ≤ p^m + (T ∩ V).card := by
    have H := card_le_card (union_subset A (show V ⊆ range (p^m) from
      (filter_subset _ _).trans R))
    rw [card_range] at H
    rw [←card_union_add_card_inter]
    omega
  have B : S.card ≤ p^m := by simpa using card_le_card R
  have C : (p-1)*S.card + S.card ≤ p^m + (p-1)*V.card := price_rich R
  have M := Nat.mul_le_mul_left (p-1) Q
  rw [mul_add,mul_add] at M
  have P := (prime p).pos
  have Y : p*(p^m-S.card) + (p-1)*S.card + S.card = (p-1)*p^m + p^m := by
    rw [Nat.mul_sub, Nat.sub_mul, Nat.sub_mul, one_mul, one_mul]
    have := Nat.mul_le_mul_left p B
    have := Nat.le_mul_of_pos_left S.card P
    have := Nat.le_mul_of_pos_left (p^m) P
    omega
  have J : (p-1)*T.card ≤ (p-1)*(T ∩ V).card + p*(p^m-S.card) := by omega
  have U := Nat.mul_le_mul_left ((h+1)*l) J
  rw [mul_add,←mul_assoc _ p] at U
  have G := Nat.mul_le_mul_left ((h+1)*(p-1)) L
  rw [show (h+1)*(p-1)*(l*T.card)=(h+1)*l*((p-1)*T.card) by ring,
      add_mul,one_mul,add_mul] at G
  have I : (p-1)*p^m ≤ (h+1)*l*((p-1)*(T ∩ V).card) := by omega
  rw [show (h+1)*l*((p-1)*(T ∩ V).card)=(p-1)*((h+1)*l*(T ∩ V).card) by ring] at I
  exact Nat.le_of_mul_le_mul_left I (by have := (prime p).two_le;omega)

end
end Torus.Chain.Canopy.Tangent
