import TorusFiveArborEnergyMass
namespace Torus.Chain.Canopy.Energy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.PrimeBudget
open scoped Classical
open Torus.Compression.Pivot.Majority.Rays.Fan
variable {ι : Type} {p a d b k j m n h t : ℕ} {u v : ι} {S : Finset ι}
variable {f : ι → Point}

theorem price (_P : p.Prime) (M : 0<a) :
    p * bound p a h = (2*p+1+h*(p-1))*p^a := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero M.ne'
  have D : p^(r+1)-p^r = (p-1)*p^r := by
    rw [pow_succ',Nat.sub_mul,one_mul]
  rw [bound, Nat.succ_sub_one, D, pow_succ']
  ring

theorem packed (E : early p d f S) (L : late p d k b f S) (B : S.card = b * p^k)
    (U : 0 < S.card) :
    S.card * ((p+d*(p-1))*S.card+k*(p-1)*p^(d+k)) ≤ p * mass p (d+k) f S := by
  rw [mass_eq,sum_range_add,mul_add p,mul_add p]
  have J := Nat.add_le_add (le_refl (p*S.card^2)) (Nat.add_le_add E.pay (L.pay B U))
  apply le_trans _ J
  exact le_of_eq (by ring)

theorem estimate (P : p.Prime) (M : 0<d+k) (C : Cap (p^(d+k)) (p^(d+k+h)) f)
    (X : ∀ i j, i ≠ j → ¬ (p:ℤ)^(d+k) ∣ (f j).1-(f i).1)
    (E : early p d f S) (L : late p d k b f S) (B : S.card = b * p^k) (U : 0 < S.card) :
    (p+d*(p-1))*b + k*(p-1)*p^d ≤ (2*p+1+h*(p-1))*p^d := by
  have K := (packed E L B U).trans (Nat.mul_le_mul_left p (mass_le P M C X))
  rw [mul_left_comm p S.card,price P M] at K
  have W := Nat.le_of_mul_le_mul_left K U
  rw [B,pow_add] at W
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos P.pos (n:=k))
  simpa only [add_mul,mul_assoc] using W

/-- Only the height left after reserving the last k input digits matters. -/
theorem density (P : p.Prime) (M : 0<d+k) (C : Cap (p^(d+k)) (p^(d+k+h)) f)
    (X : ∀ i j, i ≠ j → ¬ (p:ℤ)^(d+k) ∣ (f j).1-(f i).1)
    (E : early p d f S) (L : late p d k b f S) (B : S.card = b * p^k)
    (H : h+1 ≤ k+t) :
    (p+d*(p-1))*b ≤ (p+2+t*(p-1))*p^d := by
  by_cases U : 0 < S.card
  · have V := estimate P M C X E L B U
    have W := Nat.mul_le_mul_right (p^d) (Nat.mul_le_mul_right (p-1) H)
    have R : (p-1)*p^d + p^d = p*p^d := by
      rw [←add_one_mul,Nat.sub_add_cancel P.one_le]
    simp only [add_mul,one_mul,mul_assoc,two_mul] at V W ⊢
    omega
  have Z : b = 0 := by
    by_contra G
    exact U (B.symm ▸ Nat.mul_pos (Nat.pos_of_ne_zero G) (Nat.pow_pos P.pos))
  simp [Z]

end Torus.Chain.Canopy.Energy
