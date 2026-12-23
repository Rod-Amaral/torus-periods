import TorusFiveBoxCap
namespace Torus.Refine
open Digits Interleave
variable {a b d m n k p q t j r l x y z:ℕ} {u v w:ℤ}


theorem power_range (hm:0<m) (hk:6≤k) (sieve:m≤2^(2^(2*k-3)))
    (stop:m≤4^((k-2)*2^n+3)) : tau m (m^(n+k+3))=2*m :=
  le_antisymm (tau_bound _ _) (le_tau hm (full hm (clear_range hm hk sieve stop)))

def steps (l:ℕ) := max 6 ((l+4)/2)
def exponent (m:ℕ) :=
  let l:=Nat.clog 2 (Nat.clog 2 m)
  steps l + max 3 l

theorem uniform (hm:0<m) (wide:m≤2^(2^l)) : tau m (m^(steps l+max 3 l))=2*m := by
  have E: steps l+max 3 l=(l-3)+steps l+3:=by omega
  have lo : 6≤steps l:=le_max_left _ _
  rw [E]
  apply power_range hm lo
  · exact wide.trans (Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right (by decide) (by unfold steps;omega)))
  have S: 2^l≤8*2^(l-3) := by
    rw [show 8=2^3 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have B:=Nat.mul_le_mul_right (2^(l-3)) (show 4≤steps l-2 by omega)
  rw [show 4=2^2 by decide,←pow_mul]
  exact wide.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem sufficient (hm:1<m) (dv:m^exponent m ∣ n) : tau m n=2*m:=by
  have lo:0<m:=by omega
  have E : tau m (m^exponent m)=2*m := uniform lo ((Nat.le_pow_clog (by decide:1<2) m).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_pow_clog (by decide:1<2) _)))
  exact le_antisymm (tau_bound _ _) (E.ge.trans (mono_height hm (Nat.pow_pos lo) dv))

theorem all_widths (hm:1<m) (hn:0<n) (dv:m^exponent m ∣ n) : HasSet m n (2*m):=by
  rw [←sufficient hm dv]
  exact (tau_isGreatest hm hn).1

theorem examples : exponent (2^32)=11 ∧ exponent (2^64)=12 ∧ exponent (2^1024)=17:=by
  decide +kernel

#print axioms power_range
#print axioms uniform
#print axioms sufficient
#print axioms all_widths
#print axioms examples
end Torus.Refine
