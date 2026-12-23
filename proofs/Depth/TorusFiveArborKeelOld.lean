import TorusFiveArborKeelThird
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

def fitted (a d:ℕ) (i:F) (z f:ℕ→ℤ) : Prop :=
  ∀ x:ℕ, x<3^a → (x:F)≠i → ∀ y:ℕ, y<3^a → (y:F)≠i → z y-z x=(3:ℤ)^d*(f y-f x)

theorem stays (H:Feasible 3 a (d+b+2) z) (W:fitted a (d+1) i z f)
    (X:x<3^a) (Y:y<3^a) (U:u<3^a) (N:x≠y) (M:x≠u) (J:y≠u)
    (C:(x:F)≠i) (D:(y:F)≠i) (E:(u:F)≠i) :
    ¬Digits.Flat ((3:ℤ)^a) ((3:ℤ)^(b+2)) (pt 3 (fill i f g) x)
      (pt 3 (fill i f g) y) (pt 3 (fill i f g) u) := by
  intro Q
  apply H.free _ X _ Y _ U N M J
  obtain ⟨r,s,l,t,rx,ry,sx,sy⟩:=Digits.Flat.line
    (m:=3^a) (n:=3^(b+2)) (by rw [Nat.cast_pow,Nat.cast_pow];exact Q)
      (A:=pt 3 (fill i f g) x) (B:=pt 3 (fill i f g) y) (C:=pt 3 (fill i f g) u)
  have L (v:ℕ) (V:v<3^a) (I:(v:F)≠i) (c:ℤ)
      (P:(3:ℤ)*fill i f g v-3*fill i f g x ≡ c*t [ZMOD (3^(b+2):ℕ)]) :
      (3:ℤ)*z v-3*z x ≡ c*(3^d*t) [ZMOD (3^(d+b+2):ℕ)] := by
    have B : (3:ℤ)^d*(3*fill i f g v-3*fill i f g x) ≡ 3^d*(c*t) [ZMOD (3:ℤ)^d*(3^(b+2):ℕ)] := P.mul_left'
    rw [←mul_sub, W _ X C _ V I, show d+b+2=d+(b+2) by omega,pow_add,Nat.cast_mul,
      Nat.cast_pow]
    simp only [fill,ite_eq_right I,ite_eq_right C] at B
    convert B using 1 <;>ring
  exact ⟨r,s,l,3^d*t,rx,L y Y D _ ry,sx,L u U E _ sy⟩

end

end Torus.Pencil.Arbor.Depth.Keel
