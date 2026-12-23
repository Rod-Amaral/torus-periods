import TorusFiveArborKeelRigid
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

def strong (z:ℕ→ℤ) (i l h:F) : Prop :=
  ∀ x:ℕ,x<81 → (x:F)=h → ∀ y:ℕ,y<81 → (y:F)=h →
    ∀ k:ℕ,(3:ℤ)^k∣(y:ℤ)-x →
    (3:ℤ)^(6+k)∣z (put i (put l y))-z (put i (put l x))

theorem remove (H:Feasible 3 6 14 z) (C:strong z i l h) :
    rigid 4 4 (child (child z i) l) h := by
  intro x X I y Y J k D
  have E:= C _ X I _ Y J k D
  rw [dy H.lip,dy (Lip.sub H.lip i),←mul_assoc,
    show 6+k=2+(4+k) by omega,pow_add _ 2] at E
  exact Int.dvd_of_mul_dvd_mul_left (by decide:(3:ℤ)^2≠0) E

theorem separate (H:Feasible 3 6 14 z) (N:ρ≠σ) (C:strong z i l ρ) (D:strong z i l σ)
    (X:x<81) (I:(x:F)=ρ) (Y:y<81) (J:(y:F)=σ) :
    ¬(3:ℤ)^6∣z (put i (put l y))-z (put i (put l x)) := by
  intro V
  rw [dy H.lip,dy (Lip.sub H.lip i),←mul_assoc,show 6=2+4 by decide,pow_add _ 2] at V
  exact excludePair ((H.restrict i).restrict l) N (remove H C) (remove H D) X I Y J
    (Int.dvd_of_mul_dvd_mul_left (by decide:(3:ℤ)^2≠0) V)

theorem shiftFour (H:Feasible 3 (a+1) (d+b+2) z) (O:a<b) (A:0<a)
    (B:heightIndex 3 a≤b) (M:b+2<heightIndex 3 (a+1)) (i:F) : ¬gain (a+1) (d+1) i z := by
  intro P
  obtain ⟨_,Q,L⟩:=prepare P
  exact M.not_ge (jump H Q L O A B)

end

end Torus.Pencil.Arbor.Depth.Keel
