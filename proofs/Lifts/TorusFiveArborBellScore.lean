import TorusFiveArborRectGenuine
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

def score (x y i s:ℤ):ℤ:=i+x*s-x*i+y-y*s-y*i

noncomputable def gap (m n:ℕ) (u:Play m) (v:Play n):ℤ:=
  score (hit u (0,0)) (hit u (0,1)) (hit v (0,0)) (hit v (0,1))

theorem bit (u:Play m) (P:Point):hit u P=0 ∨ hit u P=1:=by unfold hit;split <;>simp

theorem nonneg (m n:ℕ):Positive (gap m n):=by
  intro u v
  unfold gap
  rcases bit u (0,0) with X|X <;>rcases bit u (0,1) with Y|Y <;>
    rcases bit v (0,0) with I|I <;>rcases bit v (0,1) with S|S <;>
      rw [X,Y,I,S] <;>decide

theorem weight_left (hm:0<m) (A:Point) (n:ℕ):
    mass (fun u:Play m=>fun _:Play n=>hit u A)=n:=by
  simp only [mass,row,sum_const,card_range,nsmul_eq_mul,←mul_sum,fixed_sum hm,mul_one]

theorem weight_right (hn:0<n) (A:Point) (m:ℕ):
    mass (fun _:Play m=>fun v:Play n=>hit v A)=m:=by
  rw [←mass_swap]
  exact weight_left hn A m

theorem weight_both (hm:0<m) (hn:0<n) (A B:Point):
    mass (fun u:Play m=>fun v:Play n=>hit u A*hit v B)=1:=mass_unit hm hn A B

theorem weight (hm:0<m) (hn:0<n):mass (gap m n)=(m:ℤ)+n-2:=by
  unfold gap score
  simp only [mass_add,mass_sub,weight_left hm,weight_right hn,weight_both hm hn]
  ring

def turn (hp:p.Prime) (x y:ℤ):Play p:=by
  refine ⟨fun z=>if digit p z=0 then x else y,?_⟩
  intro d D u v E
  rcases (Nat.dvd_prime hp).mp D with M|M
  · rw [M];simp [Int.modEq_iff_dvd]
  rw [M] at E
  dsimp only
  rw [(digit_eq hp.pos _ _).mpr E]

theorem at_zero (hp:p.Prime) (x y:ℤ):
    hit (turn hp x y) (0,0)=if digit p x=0 then 1 else 0:=by
  have K:(0:ℤ)≡x [ZMOD p] ↔ digit p x=0:=by rw [←digit_eq hp.pos];simp [digit,eq_comm]
  simp only [hit,turn,show digit p 0=0 by simp [digit],↓reduceIte,K]

theorem at_one (hp:p.Prime) (x y:ℤ):
    hit (turn hp x y) (0,1)=if digit p y=0 then 1 else 0:=by
  have K:(0:ℤ)≡y [ZMOD p] ↔ digit p y=0:=by rw [←digit_eq hp.pos];simp [digit,eq_comm]
  have V:digit p 1=1:=by simpa using digit_self hp.one_lt
  simp only [hit,turn,V,one_ne_zero,↓reduceIte,K]

end Bell


end Rect

end Torus.Projection.Energy.Fill
