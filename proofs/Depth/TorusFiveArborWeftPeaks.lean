import TorusFiveArborWeftResult
namespace Torus.Pencil.Stagger
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b g x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {r:ZMod 3}

def peak (a d:ℕ) (r:F) (z:ℕ→ℤ):ℕ:=
  (range (3^(a+1))).sup (load (a+1) d r z)

theorem low_peaks (a b:ℕ) (W:(a+1)*(2*(a+1))≤b+1):
    ∑w∈Allowed 3 (b+1),peak a w.1 w.2 (code a)<(2*(a+1)+5)*3^a:=by
  apply lt_of_le_of_lt _ ((cover_sum a b).trans_lt (strict_budget a))
  apply sum_le_sum
  rintro ⟨d,r⟩ C
  apply Finset.sup_le
  intro x X
  have K:r≠0 ∨ (a+1)*(2*(a+1))≤d+1:=by
    rcases (allowed_iff.mp C).2 with R|R
    · exact .inl R
    exact .inr (by omega)
  exact (Nat.le_add_right _ _).trans (upper (mem_range.mp X) K)

theorem common (a x y:ℕ):(3:ℤ)^a∣code a y-code a x:=by
  unfold code
  rw [←mul_sub]
  exact dvd_mul_right _ _

theorem different_last (a:ℕ) (x:ℕ) (X:x<3^a):
    Exact 3 a (code a (x+3^a)-code a x):=by
  have E:Exact 2 0 (((x+3^a:ℕ):ℤ)-x):=by
    rw [Exact,pow_zero,pow_one,Nat.cast_add,add_sub_cancel_left]
    refine ⟨one_dvd _,?_⟩
    rw [Nat.cast_pow]
    have P:Prime ((2:ℕ):ℤ):=by norm_num;decide
    exact fun V=>(by decide:¬((2:ℕ):ℤ)∣((3:ℕ):ℤ)) (P.dvd_of_dvd_pow V)
  have Y:x+3^a<3^(a+1):=by rw [pow_succ'];omega
  simpa only [mul_zero,add_zero] using
    code_exact (X.trans_le (Nat.pow_le_pow_right (by decide:0<3) (Nat.le_succ a))) Y (by omega:0<2*(a+1)) E
end Torus.Pencil.Stagger
