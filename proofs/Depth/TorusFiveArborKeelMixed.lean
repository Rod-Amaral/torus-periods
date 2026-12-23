import TorusFiveArborKeelSides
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

theorem different (L:Lip 3 f) (G:Lip 3 g) (H:a+2≤b)
    (X:x<3^a) (Y:y<3^a) (N:x≠y)
    (C:((x:F)=i ↔ (y:F)=i)) (D:¬((x:F)=i ↔ (u:F)=i)) :
    ¬Digits.Flat ((3:ℤ)^a) ((3:ℤ)^b) (pt 3 (fill i f g) x)
       (pt 3 (fill i f g) y) (pt 3 (fill i f g) u) := by
  refine Digits.exclude (prime 3) (Nat.zero_le a) (by omega:2≤b) (by simp) ?_ (far D) ?_
  · intro E
    have V : ((3:ℕ):ℤ)^a ∣ (y:ℤ)-x := E
    rw [← Int.natCast_pow,← Int.modEq_iff_dvd,Int.natCast_modEq_iff] at V
    exact N (V.eq_of_lt_of_lt X Y)
  intro k _ K Q
  refine ⟨by omega,?_⟩
  have E := tied L G C (k:=k) Q
  change (3:ℤ)^(k+2)∣3*fill i f g y-3*fill i f g x
  rw [←mul_sub, pow_succ' _ (k+1)]
  exact mul_dvd_mul_left _ E

theorem oneSide (L:Lip 3 f) (G:Lip 3 g) (H:a+2≤b)
    (X:x<3^a) (Y:y<3^a) (U:u<3^a) (N:x≠y) (M:x≠u) (J:y≠u)
    (Q:Digits.Flat ((3:ℤ)^a) ((3:ℤ)^b) (pt 3 (fill i f g) x)
       (pt 3 (fill i f g) y) (pt 3 (fill i f g) u)) :
    ((x:F)=i ∧ (y:F)=i ∧ (u:F)=i) ∨ ((x:F)≠i ∧ (y:F)≠i ∧ (u:F)≠i) := by
  have B : (((x:F)=i ↔ (y:F)=i) → ((x:F)=i ↔ (u:F)=i)) :=
    fun C=>Classical.byContradiction fun D=>different L G H X Y N C D Q
  have V : (((x:F)=i ↔ (u:F)=i) → ((x:F)=i ↔ (y:F)=i)) :=
    fun C=>Classical.byContradiction fun D=>different L G H X U M C D Q.swap
  have W : (((y:F)=i ↔ (u:F)=i) → ((y:F)=i ↔ (x:F)=i)) :=
    fun C=>Classical.byContradiction fun D=>different L G H Y U J C D Q.rotate
  tauto

end

end Torus.Pencil.Arbor.Depth.Keel
