import TorusFiveArborWeftClose
namespace Torus.Pencil.Stagger
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b g x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {r:ZMod 3}

theorem precision {α U:ℤ} (E:Exact 3 d U)
    (Q:(3:ℤ)^(d+m)∣α*U):(3:ℤ)^m∣α:=by
  obtain ⟨w,W⟩:=E.1
  have K:¬(3:ℤ)∣w:=by
    intro I
    apply E.2
    rw [W,pow_succ]
    exact mul_dvd_mul_left _ I
  rw [W,pow_add,mul_left_comm] at Q
  have M:=(mul_dvd_mul_iff_left (pow_ne_zero _ (by decide:(3:ℤ)≠0))).mp Q
  have prime:Prime (3:ℤ):=by norm_num;decide
  exact prime.pow_dvd_of_dvd_mul_right m K M

theorem parallel {X Y Z:Point}
    (L:Line (3^m) (3^n) X Y Z) (V:d+m≤n)
    (P:(3:ℤ)^(d+m)∣Y.2-X.2) (E:Exact 3 d (Z.2-X.2)):
    (3:ℤ)^m∣Y.1-X.1:=by
  obtain ⟨i,j,u,v,I,J,K,H⟩:=L
  rw [Nat.cast_pow] at I J H
  have W:(3:ℤ)^m∣i:=by
    apply precision E
    have Q:i*(Z.2-X.2)≡j*(Y.2-X.2) [ZMOD (3:ℤ)^n]:=by
      apply (H.mul_left i).trans
      rw [mul_left_comm]
      exact (J.mul_left j).symm
    have G:=(pow_dvd_pow _ V).trans (Int.modEq_iff_dvd.mp Q)
    have T:=dvd_sub (dvd_mul_of_dvd_right P j) G
    rwa [sub_sub_cancel] at T
  have G:=Int.modEq_iff_dvd.mp I
  have T:=dvd_sub (dvd_mul_of_dvd_left W u) G
  rwa [sub_sub_cancel] at T

theorem reversed_line {X Y Z:Point}
    (L:Line m n X Y Z):Line m n X Z Y:=by
  obtain ⟨i,j,u,v,I,J,K,H⟩:=L
  exact ⟨j,i,u,v,K,H,I,J⟩

theorem turned_line {X Y Z:Point}
    (L:Line m n X Y Z):Line m n Y Z X:=by
  obtain ⟨i,j,u,v,I,J,K,H⟩:=L
  refine ⟨j-i,-i,u,v,?_,?_,?_,?_⟩
  · simpa only [sub_sub_sub_cancel_right,sub_mul] using K.sub I
  · simpa only [sub_sub_sub_cancel_right,sub_mul] using H.sub J
  · simpa only [neg_sub,neg_mul] using I.neg
  · simpa only [neg_sub,neg_mul] using J.neg
end Torus.Pencil.Stagger
