import TorusFiveArborKeelMixed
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

theorem own (G:Feasible 3 a b g) (X:x<3^a) (Y:y<3^a) (U:u<3^a)
    (N:put i x≠put i y) (M:put i x≠put i u) (J:put i y≠put i u) :
    ¬Digits.Flat ((3:ℤ)^(a+1)) ((3:ℤ)^(b+2)) (pt 3 (fill i f g) (put i x))
      (pt 3 (fill i f g) (put i y)) (pt 3 (fill i f g) (put i u)) := by
  intro Q
  apply G.free _ X _ Y _ U (fun E=>N (congrArg (put i) E))
    (fun E=>M (congrArg (put i) E)) (fun E=>J (congrArg (put i) E))
  apply Digits.Flat.line
  rw [Nat.cast_pow,Nat.cast_pow]
  rw [pow_succ',show b+2=2+b by omega,pow_add _ 2] at Q
  apply Digits.shrink (by decide:(3:ℤ)≠0) (by decide:(3:ℤ)^2≠0) Q
  all_goals simp [pt,fill,put_cast,put_div,dx]
  all_goals ring

theorem inserted (G:Feasible 3 a b g) (X:x<3^(a+1)) (Y:y<3^(a+1)) (U:u<3^(a+1))
    (N:x≠y) (M:x≠u) (J:y≠u) (C:(x:F)=i) (D:(y:F)=i) (E:(u:F)=i) :
    ¬Digits.Flat ((3:ℤ)^(a+1)) ((3:ℤ)^(b+2)) (pt 3 (fill i f g) x)
      (pt 3 (fill i f g) y) (pt 3 (fill i f g) u) := by
  obtain ⟨i₀,x',V,rfl⟩:=breakdown X
  obtain ⟨l₀,y',W,rfl⟩:=breakdown Y
  obtain ⟨h₀,u',R,rfl⟩:=breakdown U
  rw [put_cast] at C D E
  subst i₀ l₀ h₀
  exact own G V W R N M J

end

end Torus.Pencil.Arbor.Depth.Keel
