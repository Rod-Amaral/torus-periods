import TorusFiveArborOffsetOpt
namespace Torus.Compression.Sums
open Finset
open scoped Classical Pointwise
variable {p a b c k t q h r m n d:ℕ} [Fact p.Prime]
variable {A B C:Finset (Word p k)} {x y z v:Word p k} {i j:Fin k} {α β γ:ZMod p}

namespace Scale
variable {u v w:ℕ}

theorem scale_eq (M:0<m) (W:0<w):
    (w-1)/m+(w-1)+(w-1)+2≤q ↔ w≤near m q:=by
  rw [show (w-1)/m+(w-1)+(w-1)+2=(w-1)/m+2*w by omega,
    ←Nat.add_mul_div_right _ (2*w) M,←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul M,
    near,Nat.le_div_iff_mul_le (show 0<base m from Nat.succ_pos _),
    Nat.succ_mul q,base,mul_add,mul_one,mul_comm q m,←mul_assoc w, mul_comm w 2]
  omega

theorem at_scale (T:0<t) (L:d≤k):
    (units p h t-1)/p^d+(t-1)/p^d+(t-1)/p^d+2≤p^(k-d) ↔ t≤size p h k (k-d):=by
  have E:(units p h t-1)/p^d=(units p d t-1)/p^h:=by
    rw [units_sub T,units_sub T,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,mul_comm]
  rw [E,←units_sub (p:=p) (h:=d) T,
    scale_eq (pow_pos (Fact.out:p.Prime).pos _) (units_pos.mpr T),units_le,
    size,show k-(k-d)=d by omega,mul_comm]

theorem test (H:0<h) (K:0<k) (T:0<t):
    Rounded p k (units p h t) t t ↔ t≤maximum p h k:=by
  constructor
  · rintro ⟨d,D,W⟩
    exact ((at_scale T D.le).mp W).trans (optimize H (Nat.sub_le _ _))
  intro V
  have I:0<best p h k:=lt_min K (Nat.succ_pos _)
  have L:best p h k≤k:=min_le_left _ _
  refine ⟨k-best p h k,by omega,(at_scale T (Nat.sub_le _ _)).mpr ?_⟩
  rw [show k-(k-best p h k)=best p h k by omega]
  exact V

#print axioms test

end Scale

end Torus.Compression.Sums
