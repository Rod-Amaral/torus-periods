import TorusFiveSurgeCoarse
namespace Torus.Distribution.Surge
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a u x b h s H X P Z:ℕ} {S T:Finset ℕ}

theorem increase {v w:ℕ} (size:a≤b) (le:u≤r) (g:u^a*v≤r^a*w) :
    u^b*v≤r^b*w:=by
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le size
  rw [add_comm,pow_add,pow_add,mul_assoc,mul_assoc]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left le i) g

theorem end_lower {W:ℕ} (u0:0<u) (ur:u≤r)
    (room:(2^25)^s*t^(s+3)≤r*u^(s+2)) (cost:s*h≤(s+2)*r)
    (a:u^h*N ≤ (2^25)^r*r^h*W) :
    t^((s+3)*r)*N^s ≤ r^((s+3)*r)*W^s:=by
  have cap:u^(s*h)*N^s ≤ r^(s*h)*((2^25)^(s*r)*W^s):=by
    have w:=Nat.pow_le_pow_left a s
    rw [mul_pow,mul_pow,mul_pow,←pow_mul u,←pow_mul (2^25:ℕ) r s,←pow_mul r,mul_comm h s,mul_comm r s] at w
    rw [←mul_assoc,mul_comm (r^(s*h))]
    exact w
  have inc:=increase cost ur cap
  have squeeze:=Nat.pow_le_pow_left room r
  rw [mul_pow,mul_pow,←pow_mul (2^25:ℕ) s r,←pow_mul t,←pow_mul u] at squeeze
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos u0 (n:=(s+2)*r))
  calc
    _ = t^((s+3)*r)*(u^((s+2)*r)*N^s):=by ring
    _ ≤ t^((s+3)*r)*(r^((s+2)*r)*((2^25)^(s*r)*W^s)):=Nat.mul_le_mul_left _ inc
    _ = (2^25)^(s*r)*t^((s+3)*r)*(r^((s+2)*r)*W^s):=by ring
    _ ≤ (r^r*u^((s+2)*r))*(r^((s+2)*r)*W^s):=Nat.mul_le_mul_right _ squeeze
    _ = _:=by
      have e : (s+3)*r=(s+2)*r+r:=by ring
      rw [e,pow_add];ring

end Torus.Distribution.Surge
