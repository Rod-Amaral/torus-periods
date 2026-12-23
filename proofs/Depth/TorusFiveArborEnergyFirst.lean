import TorusFiveArborEnergyMark
namespace Torus.Chain.Canopy.Energy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.PrimeBudget
open scoped Classical
open Torus.Compression.Pivot.Majority.Rays.Fan
variable {ι : Type} {p a d b k j m n h t : ℕ} {u v : ι}
variable {f : ι → Point}
variable {S U : Finset ℕ} {x y r g c : ℕ} {z : ℕ → ℤ}
variable [Fact p.Prime] {s : ZMod p}
open Torus.Pencil.Arbor.Depth.Orders
open Torus.Pencil.Arbor.Depth Torus.Chain.Divide Jump

theorem many_levels (O : 2<p)
    (H : Feasible p (t+1+(a+1)) (2*(t+1+(a+1))+c) z)
    (P : Prefix p (t+1+(a+1)) t z) (R : U ⊆ range (p^t))
    (V : ∀ u ∈ U, splitAt p (t+1+(a+1)) t z u) :
    (p+(t+1)*(p-1))*(U.filter (rich p t U)).card ≤ p * expense p c * p^t := by
  let W := U.filter (rich p t U)
  have L : W ⊆ range (p^t) := (filter_subset _ _).trans R
  have B : Together p t z (tiles p t 1 W) := by
    intro x X y Y
    have Q := Nat.pow_le_pow_right (prime p).pos
      (show t+1 ≤ t+1+(a+1) by omega)
    exact P _ ((tiles.mem.mp X).1.trans_le Q) _ ((tiles.mem.mp Y).1.trans_le Q)
  have A := proportion O H tiles.sub (fun _ X => deep_class O H P R V X) B (by omega)
  rw [tiles.card (prime p).pos L, Nat.add_sub_cancel_left,pow_one,pow_succ] at A
  apply Nat.le_of_mul_le_mul_right _ (prime p).pos
  calc
    _ = _ := mul_assoc _ _ _
    _ ≤ _ := A
    _ = _ := by ring

/-- Count the input classes modulo p^t on which the first varying
    output digit actually changes. This permits any number of constant classes. -/
theorem first_digit (O : 2<p)
    (H : Feasible p (t+1+(a+1)) (2*(t+1+(a+1))+c) z)
    (P : Prefix p (t+1+(a+1)) t z) (R : U ⊆ range (p^t))
    (V : ∀ u ∈ U, splitAt p (t+1+(a+1)) t z u) :
    (p+(t+1)*(p-1))*(p*U.card) ≤
      ((p+(t+1)*(p-1))+p^2*expense p c)*p^t := by
  have Q := many_levels O H P R V
  apply (Nat.mul_le_mul_left _ (count_rich R)).trans
  rw [mul_add,add_mul _ (p^2*expense p c)]
  apply Nat.add_le_add_left
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left p Q).trans (le_of_eq (by ring))

theorem all_rich (_X : x ∈ range (p^t)) : rich p t (range (p^t)) x := by
  intro j J
  let y := (x+p^j)%p^t
  have V := Nat.modEq_iff_dvd.mp (same_residue (p:=p) (d:=t) (x+p^j)).symm
  rw [Nat.cast_pow,Nat.cast_add,Nat.cast_pow] at V
  have V' : (p:ℤ)^t ∣ (y:ℤ)-((x:ℤ)+p^j) := V
  have D := (pow_dvd_pow _ J).trans V'
  have A : Exact p j (((x:ℤ)+p^j)-x) := by
    rw [add_sub_cancel_left]
    exact ⟨dvd_refl _,by
      rw [pow_succ]
      intro Q
      have U : (p:ℤ) ∣ 1 := Int.dvd_of_mul_dvd_mul_left
        (pow_ne_zero j (Int.natCast_ne_zero.mpr (prime p).ne_zero))
        (by rwa [mul_one])
      exact (prime p).not_dvd_one (by exact_mod_cast U)⟩
  refine ⟨y,mem_range.mpr (Nat.mod_lt _ (Nat.pow_pos (prime p).pos)),?_⟩
  rw [show (y:ℤ)-x=((x:ℤ)+p^j-x)+(y-(x+p^j)) by ring]
  exact ⟨dvd_add A.1 ((pow_dvd_pow _ (Nat.le_succ j)).trans D),
    fun N => A.2 ((dvd_add_left D).mp N)⟩

theorem everywhere (O : 2<p)
    (H : Feasible p (t+1+(a+1)) (2*(t+1+(a+1))+c) z)
    (P : Prefix p (t+1+(a+1)) t z)
    (V : ∀ u < p^t, splitAt p (t+1+(a+1)) t z u) :
    p+(t+1)*(p-1) ≤ p * expense p c := by
  have Q := many_levels O H P (Subset.rfl : range (p^t) ⊆ range (p^t))
    (fun u X => V u (mem_range.mp X))
  rw [filter_eq_self.mpr (fun x X => all_rich X),card_range] at Q
  exact Nat.le_of_mul_le_mul_right Q (Nat.pow_pos (prime p).pos)

#print axioms first_digit
#print axioms everywhere
end Torus.Chain.Canopy.Energy
