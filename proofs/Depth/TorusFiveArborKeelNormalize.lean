import TorusFiveArborKeelJoin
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

def gain (a d:ℕ) (i:F) (z:ℕ→ℤ) : Prop :=
  ∀ x:ℕ, x<3^a → (x:F)≠i → ∀ y:ℕ, y<3^a → (y:F)≠i →
    ∀ k:ℕ,(3:ℤ)^k∣(y:ℤ)-x → (3:ℤ)^(d+k)∣z y-z x

theorem gain.divide (P:gain a d i z) (X:x<3^a) (I:(x:F)≠i) :
    ∃f,fitted a d i z f ∧ ∀ y:ℕ, y<3^a → (y:F)=i → f y=0 := by
  let f := fun y:ℕ=> if (y:F)=i then (0:ℤ) else (z y-z x)/(3:ℤ)^d
  have E (y:ℕ) (Y:y<3^a) (J:(y:F)≠i) : (3:ℤ)^d*f y=z y-z x := by
    rw [show f y=(z y-z x)/(3:ℤ)^d by simp [f,J]]
    exact Int.mul_ediv_cancel' (P _ X I _ Y J 0 (by simp))
  refine ⟨f,?_,fun y _ Y=>by simp [f,Y]⟩
  intro u U B v V C
  rw [mul_sub,E _ V C,E _ U B]
  ring

theorem localLip (P:gain a d i z) (Q:fitted a d i z f)
    (R:∀ y:ℕ, y<3^a → (y:F)=i → f y=0)
    (X:x<3^a) (Y:y<3^a) (K:(3:ℤ)^k∣(y:ℤ)-x) : (3:ℤ)^k∣f y-f x := by
  cases k with
  | zero=>simp
  | succ k=>
    have E:(x:F)=(y:F):=by
      have W:(3:ℤ)∣(y:ℤ)-x:=(dvd_pow_self _ (Nat.succ_ne_zero k)).trans K
      have T:= (ZMod.intCast_zmod_eq_zero_iff_dvd ((y:ℤ)-x) 3).mpr W
      simpa [sub_eq_zero,eq_comm] using T
    by_cases I:(x:F)=i
    · rw [R _ X I,R _ Y (E.symm.trans I), sub_self]
      exact dvd_zero _
    have J:(y:F)≠i:=by rwa [← E]
    have V:=P _ X I _ Y J _ K
    rw [Q _ X I _ Y J, pow_add] at V
    exact Int.dvd_of_mul_dvd_mul_left (by positivity:(3:ℤ)^d≠0) V

end

end Torus.Pencil.Arbor.Depth.Keel
