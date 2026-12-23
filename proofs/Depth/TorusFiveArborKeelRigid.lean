import TorusFiveArborKeelGrid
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

def rigid (a d:ℕ) (z:ℕ→ℤ) (i:F) : Prop :=
  ∀ x:ℕ,x<3^a → (x:F)=i → ∀ y:ℕ,y<3^a → (y:F)=i →
    ∀ k:ℕ,(3:ℤ)^k∣(y:ℤ)-x → (3:ℤ)^(d+k)∣z y-z x

theorem rigid.all (C:rigid a d z i) (X:x<3^a) (I:(x:F)=i) (Y:y<3^a) (J:(y:F)=i) :
    (3:ℤ)^d∣z y-z x := C _ X I _ Y J 0 (by simp)

theorem agree (E:(x:F)=(y:F)) : (3:ℤ)∣(y:ℤ)-x :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd ((y:ℤ)-x) 3).mp (by simp [E])

theorem digit (D:(3:ℤ)∣(y:ℤ)-x) : (x:F)=(y:F) := by
  have E:=(ZMod.intCast_zmod_eq_zero_iff_dvd ((y:ℤ)-x) 3).mpr D
  simpa [sub_eq_zero,eq_comm] using E

theorem excludePair (H:Feasible 3 4 12 z) (N:i≠l) (C:rigid 4 4 z i) (D:rigid 4 4 z l)
    (X:x<3^4) (I:(x:F)=i) (Y:y<3^4) (J:(y:F)=l) :
    ¬(3:ℤ)^4∣z y-z x := by
  intro E
  obtain ⟨h,R⟩:= (show ∀i l:F,i≠l→∃h:F,∀j:F,j≠h→j=i ∨ j=l by decide) i l N
  have V (u:ℕ) (U:u<3^4) (L:(u:F)≠h) : (3:ℤ)^4∣z u-z x := by
    rcases R _ L with T|T
    · exact C.all X I U T
    simpa only [sub_add_sub_cancel] using dvd_add (D.all Y J U T) E
  apply twoRows H h
  intro u U L v W K k T
  cases k with
  | zero=> simpa using dvd_sub (V _ W K) (V _ U L)
  | succ k=>
    have F₀:=digit ((dvd_pow_self _ (Nat.succ_ne_zero k)).trans T)
    rcases R _ L with B|B
    · exact C _ U B _ W (F₀.symm.trans B) _ T
    exact D _ U B _ W (F₀.symm.trans B) _ T

end

end Torus.Pencil.Arbor.Depth.Keel
