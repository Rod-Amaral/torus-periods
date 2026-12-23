import TorusFiveArborWeftBits
namespace Torus.Pencil.Stagger
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b g x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {r:ZMod 3}

theorem bits_exact (W:0<m) (G:g<b) (E:Exact 2 g ((y:ℤ)-x)):
    Exact 3 (m*g) (bits m b y-bits m b x):=by
  induction g generalizing b x y with
  | zero=>
    obtain ⟨b,rfl⟩:=Nat.exists_eq_succ_of_ne_zero G.ne'
    rw [mul_zero,Exact,pow_zero,pow_one,bits,bits]
    refine ⟨one_dvd _,?_⟩
    have I:¬(2:ℤ)∣(y:ℤ)-x:=by simpa using E.2
    have Z:(3:ℤ)∣(3:ℤ)^m:=dvd_pow_self _ W.ne'
    have P:=Z.trans (dvd_mul_right _ (bits m b (y/2)))
    have Q:=Z.trans (dvd_mul_right _ (bits m b (x/2)))
    norm_num
    omega
  | succ g ih=>
    obtain ⟨b,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show b≠0 by omega)
    obtain ⟨L,K⟩:=exact_bit E
    have V:=ih (b:=b) (by omega) K
    rw [bits,bits,L,add_sub_add_left_eq_sub,←mul_sub,Exact,Nat.mul_succ,add_comm (m*g) m,
      add_assoc m (m*g) 1,pow_add,pow_add]
    exact ⟨mul_dvd_mul_left _ V.1,fun U=>V.2 ((mul_dvd_mul_iff_left
      (pow_ne_zero _ (by decide:(3:ℤ)≠0))).mp U)⟩

theorem code_exact (X:x<3^(a+1)) (Y:y<3^(a+1)) (G:g<2*(a+1))
    (E:Exact 2 g ((y:ℤ)-x)):
    Exact 3 (a+(a+1)*g) (code a y-code a x):=by
  have K:=bits_exact (Nat.succ_pos a) G E
  rw [code,code,Nat.mod_eq_of_lt X,Nat.mod_eq_of_lt Y,←mul_sub,Exact,
    add_assoc a ((a+1)*g) 1,pow_add,pow_add]
  exact ⟨mul_dvd_mul_left _ K.1,fun U=>K.2 ((mul_dvd_mul_iff_left
    (pow_ne_zero _ (by decide:(3:ℤ)≠0))).mp U)⟩
end Torus.Pencil.Stagger
