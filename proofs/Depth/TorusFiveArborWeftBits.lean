import TorusFiveSlackSum
import TorusFiveHoleRoute
namespace Torus.Pencil.Stagger
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b g x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {r:ZMod 3}

def bits (m:ℕ):ℕ→ℕ→ℤ
  | 0,_=>0
  | b+1,x=>(x%2:ℕ)+(3:ℤ)^m*bits m b (x/2)

def code (a:ℕ) (x:ℕ):ℤ:=(3:ℤ)^a*bits (a+1) (2*(a+1)) (x%3^(a+1))

theorem enough (a:ℕ):3^(a+1)≤2^(2*(a+1)):=by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

theorem code_lip (a:ℕ):Lip 3 (code a):=by
  intro i x y M
  unfold code
  rw [←mul_sub]
  by_cases L:i≤a
  · exact (pow_dvd_pow _ L).trans (dvd_mul_right _ _)
  have D:(↑(3^(a+1):ℕ):ℤ)∣(y:ℤ)-x:=by
    rw [Nat.cast_pow]
    exact (pow_dvd_pow _ (show a+1 ≤ i by omega)).trans M
  have K:x%3^(a+1)=y%3^(a+1):=Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr D)
  rw [K,sub_self,mul_zero]
  exact dvd_zero _

theorem bit_step (U:x%2=y%2):
    (y:ℤ)-x=2*((y/2:ℕ):ℤ)-2*((x/2:ℕ):ℤ):=by omega

theorem divide_bit (U:x%2=y%2):
    (2:ℤ)^(g+1)∣(y:ℤ)-x ↔ (2:ℤ)^g∣((y/2:ℕ):ℤ)-((x/2:ℕ):ℤ):=by
  rw [bit_step U,←mul_sub,pow_succ']
  exact mul_dvd_mul_iff_left (by decide:(2:ℤ)≠0)

theorem exact_bit (U:Exact 2 (g+1) ((y:ℤ)-x)):
    x%2=y%2 ∧ Exact 2 g (((y/2:ℕ):ℤ)-((x/2:ℕ):ℤ)):=by
  have K:(2:ℤ)∣(y:ℤ)-x:=(dvd_pow_self _ (Nat.succ_ne_zero g)).trans U.1
  have W:x%2=y%2:=by omega
  exact ⟨W,(divide_bit W).mp U.1,fun M=>U.2 ((divide_bit W).mpr M)⟩
end Torus.Pencil.Stagger
