import TorusFiveArborKeelNormalize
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

theorem prepare (P:gain (a+1) d i z) : ∃ f, fitted (a+1) d i z f ∧ Lip 3 f := by
  let l:=i+1
  have E:(put l 0:F)≠i:=by rw [put_cast];simp [l]
  obtain ⟨f,Q,R⟩:=P.divide (put_lt l (Nat.pow_pos (by decide:0<3) (n:=a))) E
  let w := fun x:ℕ=>f (x%3^(a+1))
  refine ⟨w,?_,?_⟩
  · intro x X I y Y J
    simp only [w,Nat.mod_eq_of_lt X,Nat.mod_eq_of_lt Y]
    exact Q _ X I _ Y J
  intro k x y D
  by_cases L:a+1≤k
  · have V:x%3^(a+1)=y%3^(a+1):=Digits.mod_nat.mp ((pow_dvd_pow _ L).trans D)
    simp [w,V]
  have B:=Nat.pow_pos (by decide:0<3) (n:=a+1)
  apply localLip P Q R (Nat.mod_lt x B) (Nat.mod_lt y B)
  have V:=Digits.mod_nat.mp D
  apply Digits.mod_nat.mpr
  change x%3^(a+1)%3^k=y%3^(a+1)%3^k
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega:k≤a+1)),
    Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega:k≤a+1))]
  exact V

theorem twoRows (H:Feasible 3 4 12 z) (i:F) : ¬gain 4 4 i z := by
  intro P
  obtain ⟨_,Q,L⟩:=prepare (a:=3) P
  exact noPair H Q L

end

end Torus.Pencil.Arbor.Depth.Keel
