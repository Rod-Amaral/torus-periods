import TorusFiveBoxPower
namespace Torus.Refine.Warp
open Digits Interleave
variable {a b d m n k p q t j r l x y z:ℕ} {u v w:ℤ}

theorem short (hm:0<m) (h:Near m b d x y) :
    (b:ℤ)*|(y:ℤ)-x| < m :=by
  rw [←abs_of_nonneg (Nat.cast_nonneg b : (0:ℤ) ≤ b),←abs_mul,←h.diff]
  exact abs_lt.mpr ⟨by have:=Nat.mod_lt (b*x) hm;omega,by have:=Nat.mod_lt (b*y) hm;omega⟩

theorem jump (hm:0<m) (hr:0<r) (h:Near m b d x y)
    (w:index m b r x+2≤ index m b r y) :
    (m:ℤ)<(b:ℤ)*r*((y:ℤ)-x):=by
  have v:band m (b*r) x+2≤band m (b*r) y:=by
    rw [←band_sum hr,←band_sum (x:=y) hr,h.room]
    omega
  have e:=Nat.mul_le_mul_left m v
  unfold band at e
  rw [mul_add,mul_two] at e
  have a:=Nat.mod_add_div (b*r*x) m
  have c:=Nat.mod_add_div (b*r*y) m
  have g:=Nat.mod_lt (b*r*x) hm
  have f:b*r*x+m<b*r*y:=by omega
  rw [mul_sub]
  have z:(b:ℤ)*r*x+m<b*r*y:=by exact_mod_cast f
  omega

theorem spread (hm:0<m) (hr:0<r) (h:Near m b d x y)
    (n:index m b r x≠index m b r y) (p:index m b r x%2=index m b r y%2) :
    (m:ℤ)<(b:ℤ)*r*|(y:ℤ)-x|:=by
  rcases (by omega:index m b r x+2≤ index m b r y ∨ index m b r y+2≤ index m b r x) with v|v
  · exact (jump hm hr h v).trans_le (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  rw [abs_sub_comm]
  exact (jump hm hr h.flip v).trans_le (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))

theorem exclude (hm:0<m) (hr:0<r) (h:Near m b d x y) (g:Near m b d x z)
    (n:index m b r x≠index m b r y) (p:index m b r x%2=index m b r y%2)
    (small:|v-u|≤k) (positive:0<k) (large:(r:ℤ)*k≤|w-u|) : area x y z u v w≠0:=by
  intro E
  have f:|(y:ℤ)-x| * |w-u|=|(z:ℤ)-x| * |v-u|:=by
    rw [←abs_mul,←abs_mul,sub_eq_zero.mp E,mul_comm (v-u)]
  have hi:=mul_lt_mul_of_pos_right (spread hm hr h n p) (by exact_mod_cast positive:(0:ℤ)<k)
  have lo:=mul_le_mul_of_nonneg_left large (show 0≤(b:ℤ)*|(y:ℤ)-x| by positivity)
  have a:=mul_le_mul_of_nonneg_left small (show 0≤(b:ℤ)*|(z:ℤ)-x| by positivity)
  have t:=mul_lt_mul_of_pos_right (short hm g) (by exact_mod_cast positive:(0:ℤ)<k)
  nlinarith only [lo,hi,a,t,congrArg (fun z:ℤ=>(b:ℤ)*z) f]

#print axioms exclude
end Torus.Refine.Warp
