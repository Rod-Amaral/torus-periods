import TorusFiveSurgeLarge
namespace Torus.Distribution.Surge
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a u x b h s H X P Z:ℕ} {S T:Finset ℕ}

theorem coarse (tr:t≤r) (pr:0<r) (high:h≤2*r) :
    16^h*h.factorial*32^(t+2) ≤ (2^25)^r*r^h:=by
  have sm:h.factorial ≤ (2*r)^h:= (Nat.factorial_le_pow h).trans (Nat.pow_le_pow_left high h)
  calc
    _ ≤ 16^h*(2*r)^h*32^(t+2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ sm)
    _ = 32^(h+(t+2))*r^h := by
      rw [mul_pow,←mul_assoc (16^h),←mul_pow,pow_add];ring
    _ ≤ 32^(5*r)*r^h := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = _ := by rw [pow_mul];rfl

theorem end_upper (st:0<s) (room:1024^s*t≤r) {W:ℕ} (a:r^r*W≤(1024*t)^r*N)
    (pr:0<r) :
    r^((s-1)*r)*W^s ≤ t^((s-1)*r)*N^s:=by
  have w:=Nat.pow_le_pow_left a s
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul,mul_comm r s] at w
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos pr (n:=r))
  calc
    _ = r^(s*r)*W^s:=by rw [←mul_assoc,←pow_add,Nat.sub_mul,one_mul,Nat.add_sub_of_le
      (Nat.le_mul_of_pos_left _ st)]
    _ ≤ _:=w
    _ = (1024^s*t)^r*(t^((s-1)*r)*N^s):=by
      have e:s*r=r+(s-1)*r:=by rw [Nat.sub_mul,one_mul,Nat.add_sub_of_le (Nat.le_mul_of_pos_left _ st)]
      rw [mul_pow (1024:ℕ) t,pow_mul (1024:ℕ),e,pow_add t,mul_pow];ring
    _ ≤ _:=Nat.mul_le_mul_right _ (Nat.pow_le_pow_left room _)

end Torus.Distribution.Surge
