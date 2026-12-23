import TorusFiveArborZipWrite
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

namespace Interleave
open Torus.Digits Torus.Compression.Pivot
variable {X Y Z U V:ℤ} {c h r u v w:ℕ} {P Q R:Point}

variable {s f g:ℕ}

def base (a x:ℕ):ℤ:=(x%2:ℕ)+2*write 2 2 a (x/2)
def shift (h r:ℕ):ℤ:=4*write 2 2 h r
def blue (a h x r:ℕ):Point:=((x/2:ℕ),base a x+shift h r)
def red (p h x r:ℕ):Point:=(r,write p 1 (2*h+1) x+(p:ℤ)^(2*h+1)*r^2)

theorem bound_diff (X:x<2^k) (Y:y<2^k) (N:x≠y):
    ¬(2:ℤ)^k∣(y:ℤ)-x:=by
  intro V
  have B:x≡y [MOD 2^k]:=Nat.modEq_iff_dvd.mpr (by simpa using V)
  exact N (B.eq_of_lt_of_lt X Y)

theorem base_zero (V:Exact 2 0 ((y:ℤ)-x)):Exact 2 0 (base a y-base a x):=by
  have U:=V.2
  norm_num at U
  rw [Exact,base,base]
  norm_num
  omega

theorem base_order (V:Exact 2 (j+1) ((y:ℤ)-x)) (A:j<a):
    Exact 2 (2*j+1) (base a y-base a x):=by
  have E:=low_two ((dvd_pow_self _ (by omega:j+1≠0)).trans V.1)
  have D:=scale (write_order (p:=2) (by decide:0<2) (exact_two V) A) 1
  rw [base,base,E,add_sub_add_left_eq_sub,←mul_sub,add_comm]
  simpa only [Nat.cast_ofNat,pow_one] using D

theorem shifted (R:r<2^h) (S:s<2^h) (N:r≠s):
    ∃i<h,Exact 2 (2+2*i) (shift h s-shift h r):=by
  obtain ⟨i,I,B⟩:=order (p:=2) (bound_diff R S N)
  have D:=scale (write_order (p:=2) (by decide:0<2) B I) 2
  refine ⟨i,I,?_⟩
  rw [shift,shift,←mul_sub]
  norm_num at D ⊢
  exact D

theorem shift_even (h r s:ℕ):(2:ℤ)∣shift h s-shift h r:=by unfold shift;omega

theorem unlike (A:Exact 2 (2*l+1) X) (R:r<2^h) (S:s<2^h):
    ¬(2:ℤ)^(2*l+2)∣X+(shift h s-shift h r):=by
  by_cases N:r=s
  · rw [N,sub_self,add_zero]
    exact A.2
  obtain ⟨i,I,E⟩:=shifted R S N
  rcases lt_or_ge (2*l+1) (2+2*i) with V|V
  · exact (preserve A ((pow_dvd_pow _ V).trans E.1)).2
  rw [add_comm X]
  have F:=preserve E ((pow_dvd_pow _ (show 2+2*i+1≤2*l+1 by omega)).trans A.1)
  exact fun Y=>F.2 ((pow_dvd_pow _ (by omega:2+2*i+1≤2*l+2)).trans Y)

end Interleave

end Torus.Chain.Canopy
