import TorusFiveArborBellScore
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Rect
variable {q l h i j:ℕ} {A B:Point}

variable {u v w:Play m} {g h₁:Play n} {D E:Play m→Play n→ℤ}


namespace Bell
open Genuine

theorem cover (hp:p.Prime) (hq:q.Prime) {D:Play p→Play q→ℤ} (H:Made p q D):
    D (turn hp 1 1) (turn hq 0 0)≤
      D (turn hp 1 1) (turn hq 1 0)+D (turn hp 0 1) (turn hq 0 1)+D (turn hp 1 0) (turn hq 0 0):=by
  induction H with
  | zero=>norm_num
  | unit A B=>
    have Z (u:Play p) (v:Play q):0≤atom p q A B u v:=mul_nonneg (hit_nonneg _ _) (hit_nonneg _ _)
    by_cases K:digit q B.2=0
    · by_cases T:digit p A.2=0
      · have E:atom p q A B (turn hp 1 1) (turn hq 0 0)=
            atom p q A B (turn hp 1 0) (turn hq 0 0):=by simp [atom,hit,turn,T]
        rw [E]
        exact le_add_of_nonneg_left (add_nonneg (Z _ _) (Z _ _))
      have E:atom p q A B (turn hp 1 1) (turn hq 0 0)=
          atom p q A B (turn hp 0 1) (turn hq 0 1):=by simp [atom,hit,turn,T,K]
      rw [E]
      exact (le_add_of_nonneg_left (Z _ _)).trans (le_add_of_nonneg_right (Z _ _))
    have E:atom p q A B (turn hp 1 1) (turn hq 0 0)=
        atom p q A B (turn hp 1 1) (turn hq 1 0):=by simp [atom,hit,turn,K]
    rw [E]
    exact (le_add_of_nonneg_right (Z _ _)).trans (le_add_of_nonneg_right (Z _ _))
  | add _ _ h g=>dsimp;omega

theorem obstruction (hp:p.Prime) (hq:q.Prime):¬Made p q (gap p q):=by
  intro H
  have K:=cover hp hq H
  have Z (p:ℕ):digit p 0=0:=by simp [digit]
  have V (p:ℕ) (P:p.Prime):digit p 1=1:=by simpa using digit_self P.one_lt
  simp only [gap,at_zero,at_one,Z,V p hp,V q hq,one_ne_zero,↓reduceIte] at K
  exact (by decide:¬score 0 0 1 1≤score 0 0 0 1+score 1 0 1 0+score 0 1 1 1) K

end Bell


end Rect

end Torus.Projection.Energy.Fill
