import TorusFiveArborPrismSlice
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

theorem shorten (D : j ≤ m) :
    (p-1)*raw p j f S + p^(m+1)*S.card ≤
    (p-1)*raw p m f S + p^(j+1)*S.card := by
  induction D with
  | refl => exact le_rfl
  | @step i _ ih =>
    have E : S.card ≤ pairs p (i+1) f S := by
      rw [pairs]
      calc
        _ = ∑ _u ∈ S, (1:ℕ) := by simp
        _ ≤ _ := by
          apply sum_le_sum
          intro u U
          have L := single_le_sum (f:=fun v => hit p (i+1) (f u) (f v))
            (fun _ _ => Nat.zero_le _) U
          simpa [hit,Energy.same] using L
    have H := Nat.mul_le_mul_left ((p-1)*p^(i+1)) E
    have P := (prime p).pos
    rw [show raw p (i+1) f S = raw p i f S + p^(i+1)*pairs p (i+1) f S by
      rw [raw,raw,sum_range_succ],mul_add (p-1),←mul_assoc (p-1) (p^(i+1)),
      show p^(i.succ+1)*S.card = (p-1)*p^(i+1)*S.card + p^(i+1)*S.card from by
        rw [←add_mul,←add_one_mul,show p-1+1=p by omega, show i.succ=i+1 by rfl, pow_succ' _ (i+1)]]
    omega

theorem trim (C : Cap (p^(m+1)) (p^(m+1+h)) f)
    (X : ∀ i j, i ≠ j → ¬ (p:ℤ)^(m+1) ∣ (f j).1-(f i).1) (S : Finset ι) (D : j ≤ m) :
    p*S.card^2 + (p-1)*raw p j f S ≤
      ((p+1+h*(p-1))*p^(m+1)+p^(j+1))*S.card := by
  have B := slice_raw C X S
  have E := shorten (p:=p) (S:=S) (f:=f) D
  rw [show (p+2+h*(p-1))*p^(m+1)*S.card =
    (p+1+h*(p-1))*p^(m+1)*S.card + p^(m+1)*S.card by ring] at B
  rw [add_mul]
  omega

theorem trimmed (H : Feasible p (m+1) (m+1+(d+h)+1) z)
    (L : T ⊆ range (p^(m+1))) (K : Together p d z T) (r : ZMod p) (D : j ≤ m) :
    p*T.card^2 + (p-1)*(∑ i ∈ range j, (T.card^2-p*inside T (i+1) d r z)) ≤
      ((p+1+h*(p-1))*p^(m+1)+p^(j+1))*T.card := by
  have X : ∀ i j : ↥T, i ≠ j →
      ¬ (p:ℤ)^(m+1) ∣ (patch p d z j).1-(patch p d z i).1 := by
    intro i j I D
    apply I
    change (p:ℤ)^(m+1) ∣ (j.val:ℤ)-i.val at D
    rw [←Int.natCast_pow,←Int.modEq_iff_dvd,Int.natCast_modEq_iff] at D
    exact Subtype.ext (D.eq_of_lt_of_lt (mem_range.mp (L i.2)) (mem_range.mp (L j.2)))
  let w := chart p d z T
  have V := trim (f:=w) (K.rectangle H L) X univ D
  have W : p*T.card^2 + (p-1)*(∑ i ∈ range j, deficit (i+1) r w univ) ≤
      ((p+1+h*(p-1))*p^(m+1)+p^(j+1))*T.card := by
    rw [card_univ,Fintype.card_coe] at V
    apply le_trans _ V
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    apply sum_le_sum
    intro i _
    exact Nat.sub_le_iff_le_add.mpr (projection _ _ _ _)
  simpa only [deficit,card_univ,Fintype.card_coe,w,spent_slice K] using W

end
end Torus.Chain.Canopy.Prism
