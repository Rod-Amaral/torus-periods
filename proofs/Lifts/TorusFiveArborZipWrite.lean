import TorusFiveArborZipStrike
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

namespace Interleave
open Torus.Digits Torus.Compression.Pivot
variable {X Y Z U V:ℤ} {c h r u v w:ℕ} {P Q R:Point}

def write (p w:ℕ):ℕ→ℕ→ℤ
  | 0,_=>0
  | k+1,x=>(x%2:ℕ)+(p:ℤ)^w*write p w k (x/2)

theorem low_two (E:(2:ℤ)∣(y:ℤ)-x):x%2=y%2:=by omega

theorem next_two (E:(2:ℤ)∣(y:ℤ)-x): (y:ℤ)-x=2*((y/2:ℕ)-(x/2:ℕ):ℤ):=by omega

theorem split_two (V:(2:ℤ)^(i+1)∣(y:ℤ)-x):
    (2:ℤ)^i∣((y/2:ℕ):ℤ)-(x/2:ℕ):=by
  rw [pow_succ'] at V
  have E:=(dvd_mul_right (2:ℤ) ((2:ℤ)^i)).trans V
  rw [next_two E] at V
  exact (Int.mul_dvd_mul_iff_left (by decide:(2:ℤ)≠0)).mp V

theorem exact_two (V:Exact 2 (i+1) ((y:ℤ)-x)):
    Exact 2 i (((y/2:ℕ):ℤ)-(x/2:ℕ)):=by
  change (2:ℤ)^(i+1)∣(y:ℤ)-x ∧ ¬(2:ℤ)^(i+1+1)∣(y:ℤ)-x at V
  refine ⟨split_two V.1,fun Q=>V.2 ?_⟩
  have E:(2:ℤ)∣(y:ℤ)-x:=(dvd_pow_self _ (by omega:i+1≠0)).trans V.1
  rw [pow_succ',next_two E]
  exact mul_dvd_mul_left _ Q

omit [Fact p.Prime] in
theorem write_same (V:(2:ℤ)^k∣(y:ℤ)-x):write p w k y=write p w k x:=by
  induction k generalizing y x with
  | zero=>rfl
  | succ k ih=>
    have E:=low_two ((dvd_pow_self _ (by omega:k+1≠0)).trans V)
    rw [write,write,E,ih (split_two V)]

theorem write_order (W:0<w) (V:Exact 2 i ((y:ℤ)-x)) (A:i<k):
    Exact p (w*i) (write p w k y-write p w k x):=by
  induction i generalizing x y k with
  | zero=>
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
    rw [mul_zero,write,write,add_sub_add_comm,←mul_sub]
    have N:x%2≠y%2:=by
      intro E
      have:=V.2
      norm_num at this
      omega
    apply preserve (apart ((Nat.mod_lt x (by decide:0<2)).trans_le (prime p).two_le)
      ((Nat.mod_lt y (by decide:0<2)).trans_le (prime p).two_le) N)
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ W) _
  | succ i ih=>
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
    have E:=low_two ((dvd_pow_self _ (by omega:i+1≠0)).trans V.1)
    rw [write,write,E,add_sub_add_left_eq_sub,←mul_sub,Nat.mul_succ,add_comm]
    exact scale (ih (exact_two V) (by omega)) w

end Interleave

end Torus.Chain.Canopy
