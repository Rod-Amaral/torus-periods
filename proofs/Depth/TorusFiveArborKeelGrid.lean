import TorusFiveArborKeelGlobal
import TorusFiveArborGroupThree
namespace Torus.Pencil.Arbor.Depth.Keel
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a d b x y k n t u m j q r e v w : ℕ} {z g f : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l h ρ σ A B : F}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section

theorem inGrid (H:Feasible 3 6 14 z) (i l h:F) :
    ¬gain 4 4 h (child (child z i) l) :=
  twoRows ((H.restrict i).restrict l) h

theorem exception (H:Feasible 3 6 14 z) (i l h:F) :
    ∃ x:ℕ, x<81 ∧ (x:F)≠h ∧ ∃ y:ℕ, y<81 ∧ (y:F)≠h ∧
      ∃ k:ℕ, k<4 ∧ (3:ℤ)^k∣(y:ℤ)-x ∧
        ¬(3:ℤ)^(6+k)∣ z (put i (put l y))-z (put i (put l x)) := by
  by_contra! R
  apply inGrid H i l h
  intro x X I y Y J k D
  by_cases K:k<4
  · have W:=R x X I y Y J k K D
    rw [dy H.lip,dy (Lip.sub H.lip i),←mul_assoc,
      show 6+k=2+(4+k) by omega,pow_add _ 2] at W
    exact Int.dvd_of_mul_dvd_mul_left (by decide:(3:ℤ)^2≠0) W
  have E:(3:ℤ)^4∣(y:ℤ)-x:=(pow_dvd_pow _ (by omega:4≤k)).trans D
  have V:x=y:=(Digits.mod_nat.mp E).eq_of_lt_of_lt X Y
  rw [V,sub_self]
  exact dvd_zero _

end

end Torus.Pencil.Arbor.Depth.Keel
