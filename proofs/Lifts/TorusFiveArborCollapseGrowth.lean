import TorusFiveArborCollapseWeight
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Crossing
variable {u v w g h:ℤ→ℤ} {α β γ:ℤ} {i j l:ι} {S T:Finset ι} {q e:ℕ}

open Genuine

namespace Collapse

open Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.PrimeBudget
variable {h j₀ k₀:ℕ}

def slack (p:ℕ):=if p=2 then 1 else p-2

theorem slack_pos (hp:p.Prime):0<slack p:=by
  have:=hp.two_le
  unfold slack
  split <;>omega

theorem growth (hp:p.Prime) (B:2≤b):(b+1)*(p-1)≤p^b:=by
  have Z:=hp.two_le
  induction b, B using Nat.le_induction with
  | base=>
    rw [sq]
    nlinarith [Nat.sub_add_cancel hp.pos]
  | succ b B ih=>
    rw [add_mul _ 1,one_mul,pow_succ]
    have K:=Nat.mul_le_mul_right (p^b) Z
    have I:=Nat.le_self_pow (by omega:b≠0) p
    rw [mul_comm p (p^b)] at K
    omega

theorem narrow (hp:p.Prime) (ha:2≤a) (F:¬(p=3 ∧ a=3)):
    (a-a/2)*(p-1)≤slack p*p^(a/2):=by
  have B:=slack_pos hp
  have K:=hp.two_le
  by_cases L:2≤a/2
  · exact (Nat.mul_le_mul_right (p-1) (show a-a/2≤a/2+1 by omega)).trans
      ((growth hp L).trans (Nat.le_mul_of_pos_left _ B))
  by_cases W:a=2
  · subst a
    change 1*(p-1)≤slack p*p^1
    rw [one_mul,pow_one]
    exact (Nat.sub_le _ _).trans (Nat.le_mul_of_pos_left _ B)
  have T:a=3:=by omega
  subst a
  change 2*(p-1)≤slack p*p^1
  rw [pow_one]
  by_cases E:p=2
  · rw [E];decide
  have G:2≤slack p:=by unfold slack;split <;> omega
  exact Nat.mul_le_mul G (Nat.sub_le _ _)

theorem power_le (hp:p.Prime) (ha:2≤a) (F:¬(p=3 ∧ a=3)):
    (a-a/2)*(p-1)*p^(a-a/2)≤slack p*p^a:=by
  have K:=Nat.mul_le_mul_right (p^(a-a/2)) (narrow hp ha F)
  rwa [mul_assoc (slack p),←pow_add,Nat.add_sub_of_le (by omega:a/2≤a)] at K

theorem funds (_hp:p.Prime) (ha:0<a):
    p*(h*(p^a-p^(a-1))+p^(a-1))=(h*(p-1)+1)*p^a:=by
  have E:p*p^(a-1)=p^a:=by rw [←pow_succ',Nat.sub_add_cancel ha]
  rw [mul_add,mul_left_comm p h,Nat.mul_sub,E,add_mul,one_mul,mul_assoc h,Nat.sub_mul,one_mul]

theorem balance (hp:p.Prime) (ha:2≤a) (F:¬(p=3 ∧ a=3))
    (L:h+(if p=2 then 2 else 1)≤a):
    h*(p^a-p^(a-1))+p^(a-1)≤weight p a (p^a-p^(a-a/2)):=by
  have V:=power_le hp ha F
  have R:=jump hp.pos (show a-a/2≤a from Nat.sub_le _ _)
  have U:=Nat.mul_le_mul_right (p-1) L
  rw [add_mul] at U
  have B:h*(p-1)+1+slack p≤a*(p-1):=by
    have:=hp.two_le
    unfold slack
    by_cases X:p=2 <;> simp only [X,↓reduceIte] at U ⊢ <;> omega
  have G:=Nat.mul_le_mul_right (p^a) B
  rw [add_mul] at G
  apply Nat.le_of_mul_le_mul_left _ hp.pos
  rw [funds hp (by omega)]
  omega

end Collapse


end Crossing

end Torus.Projection.Energy.Fill
