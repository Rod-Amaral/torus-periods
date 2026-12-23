import TorusFiveArborZipColors
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

namespace Interleave
open Torus.Digits Torus.Compression.Pivot
variable {X Y Z U V:ℤ} {c h r u v w:ℕ} {P Q R:Point}

variable {s f g:ℕ}

def Blue (a h x y u r t s:ℕ):Prop:=
  Line (2^a) (2^(2*a-1)) (blue a h x r) (blue a h y t) (blue a h u s)

theorem line_cost (B:Blue a h x y u r r s)
    (J:j<a) (E:Exact 2 (j+1) ((y:ℤ)-x))
    (L:l≤j) (D:(2:ℤ)^l∣((u/2:ℕ):ℤ)-(x/2:ℕ)):
    (2:ℤ)^(j+l+1)∣base a u-base a x+(shift h s-shift h r):=by
  have K:(2:ℤ)^(2*j+1)∣(blue a h y r).2-(blue a h x r).2:=by
    simp only [blue,add_sub_add_right_eq_sub]
    exact (base_order E J).1
  have U:=strike (p:=2) (m:=j+l+1) B J (L.trans J.le)
    (show 2*j+1≤2*a-1 by omega) (by omega) (by omega) (exact_two E) K D
  simpa only [blue,add_sub_add_comm,Nat.cast_ofNat] using U

theorem near (B:Blue a h x y u r r s)
    (J:j<a) (E:Exact 2 (j+1) ((y:ℤ)-x)) (R:r<2^h) (S:s<2^h):
    (2:ℤ)^(j+1)∣(u:ℤ)-x:=by
  by_contra N
  obtain ⟨l,L,V⟩:=order (p:=2) N
  cases l with
  | zero=>
    have F:=preserve (base_zero (a:=a) V) (shift_even h r s)
    have D:=line_cost (l:=0) B J E (by omega) (by simp)
    exact F.2 ((pow_dvd_pow _ (by omega:0+1≤j+0+1)).trans D)
  | succ l=>
    have D:=line_cost B J E (show l≤j by omega) (exact_two V).1
    exact unlike (base_order V (by omega:l<a)) R S
      ((pow_dvd_pow _ (by omega:2*l+2≤j+l+1)).trans D)

theorem fixed (B:Blue a h x y u r r s)
    (J:j<a) (E:Exact 2 (j+1) ((y:ℤ)-x)) (R:r<2^h) (S:s<2^h)
    (H:2*h≤j):r=s:=by
  have D:=near B J E R S
  have L:=line_cost B J E le_rfl (split_two D)
  by_contra N
  obtain ⟨i,I,W⟩:=shifted R S N
  have K:(2:ℤ)^(2+2*i+1)∣base a u-base a x:=by
    have P:=low_two ((dvd_pow_self _ (by omega:j+1≠0)).trans D)
    rw [base,base,P,add_sub_add_left_eq_sub,←mul_sub]
    by_cases U:(2:ℤ)^a∣((u/2:ℕ):ℤ)-(x/2:ℕ)
    · rw [write_same U,sub_self,mul_zero]
      exact dvd_zero _
    obtain ⟨l,M,V⟩:=order (p:=2) U
    have Q:j≤l:=le_of_not_gt fun T=>V.2 ((pow_dvd_pow _ T).trans (split_two D))
    have Z:=scale (write_order (p:=2) (by decide:0<2) V M) 1
    rw [pow_one] at Z
    exact (pow_dvd_pow _ (by omega:2+2*i+1≤1+2*l)).trans Z.1
  apply W.2
  exact (dvd_add_right K).mp ((pow_dvd_pow _ (by omega:2+2*i+1≤j+j+1)).trans L)

end Interleave

end Torus.Chain.Canopy
