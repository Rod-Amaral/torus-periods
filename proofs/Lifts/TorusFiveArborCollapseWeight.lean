import TorusFiveArborCollapseToll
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

def weight (p a n:ℕ):=n+bill p a n

theorem recursion (hp:0<p) (a n:ℕ):
    weight p (a+1) n+n/p=n+p*weight p a (n/p):=by
  rw [weight,bill,weight,Nat.sub_mul,one_mul,mul_add p (_/p)]
  have:=Nat.le_mul_of_pos_left (n/p) hp
  omega

theorem complements (hp:0<p) (H:n+m+1=p^a):
    p*(weight p a n+weight p a m)=a*(p-1)*p^a:=by
  induction a generalizing n m with
  | zero=>
    rw [pow_zero] at H
    rw [show n=0 by omega,show m=0 by omega]
    simp [weight,bill]
  | succ a ih=>
    have F:=Nat.mod_add_div n p
    have G:=Nat.mod_add_div m p
    have X:=Nat.mod_lt n hp
    have Y:=Nat.mod_lt m hp
    rw [pow_succ'] at H ⊢
    have A:n/p+m/p+1=p^a:=by
      rcases lt_trichotomy (n/p+m/p+1) (p^a) with V|V|V
      · have W:=Nat.mul_le_mul_left p V
        simp only [Nat.succ_eq_add_one,mul_add,mul_one] at W
        omega
      · exact V
      have W:=Nat.mul_le_mul_left p V
      simp only [Nat.succ_eq_add_one,mul_add,mul_one] at W
      omega
    have I:=ih A
    rw [mul_add] at I
    have K:=recursion hp a n
    have R:=recursion hp a m
    have L:weight p (a+1) n+weight p (a+1) m=(p-1)*p^a+a*(p-1)*p^a:=by
      rw [Nat.sub_mul,one_mul]
      have U:p^a≤p*p^a:=Nat.le_mul_of_pos_left _ hp
      clear F G X Y
      omega
    rw [L];ring

theorem vanish (p a:ℕ):weight p a 0=0:=by
  induction a with
  | zero=>rfl
  | succ a ih=>simp only [weight,bill,Nat.zero_div,mul_zero,zero_add] at *;simp [ih]

theorem smaller (hp:0<p) (H:n<p^b) (B:b≤a):weight p a n=weight p b n:=by
  induction b generalizing n a with
  | zero=>
    rw [pow_zero] at H
    rw [show n=0 by omega,vanish,vanish]
  | succ b ih=>
    cases a with
    | zero=>omega
    | succ a=>
      have R:n/p<p^b:=(Nat.div_lt_iff_lt_mul hp).mpr (by rwa [←pow_succ])
      have L:=recursion hp a n
      rw [ih R (by omega)] at L
      have:=recursion hp b n
      omega

theorem jump (hp:0<p) (B:b≤a):
    p*weight p a (p^a-p^b)+b*(p-1)*p^b=a*(p-1)*p^a:=by
  have P:=Nat.pow_le_pow_right hp B
  have Q:=Nat.pow_pos hp (n:=b)
  have A:=complements hp (show p^a-p^b+(p^b-1)+1=p^a by omega)
  have C:=complements hp (n:=p^b-1) (m:=0) (a:=b) (show p^b-1+0+1=p^b by omega)
  rw [vanish,add_zero] at C
  rwa [smaller hp (by omega:p^b-1<p^b) B,mul_add,C] at A

end Collapse


end Crossing

end Torus.Projection.Energy.Fill
