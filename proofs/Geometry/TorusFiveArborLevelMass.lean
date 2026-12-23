import TorusFiveArborLevelMore
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

theorem matchRatio (v:Tint p (a+1) d z f) (hx:x<p^a) (hy:y<p^a)
    (M:matchAt p d 0 r ((put l y:ℤ)-put i x) (z (put l y)-z (put i x))):
    f (put l y)-f (put i x)=r*(l-i):=by
  rw [matchAt,show 0+1+d=d+1 by omega,mul_assoc] at M
  have E:=(v _ (put_lt i hx) _ (put_lt l hy)).symm.trans M
  rw [pow_succ] at E
  have U:=Int.ModEq.mul_left_cancel'
    (pow_ne_zero d (Int.natCast_ne_zero.mpr (prime p).ne_zero)) E
  rw [←ZMod.intCast_eq_intCast_iff] at U
  simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,
    ZMod.natCast_zmod_val] using U

theorem crossBound {g:ℕ→Prop} [DecidablePred g] (v:Tint p (a+1) d z f)
    (hx:x<p^a) (cond:∀u<p^(a+1),f u≠f (put i x) → g u):
    (∑r∈units p,cross a d r z i x)≤((range (p^(a+1))).filter g).card:=by
  unfold cross
  rw [card_filter,sum_digits,sum_comm]
  apply sum_le_sum
  intro l _
  rw [sum_comm]
  apply sum_le_sum
  intro y hy
  have Y:=mem_range.mp hy
  by_cases e:l=i
  · simp [e]
  let r:=(f (put l y)-f (put i x))/(l-i)
  have D:=sub_ne_zero.mpr e
  by_cases Z:r=0
  · apply le_trans (le_of_eq (sum_eq_zero ?_)) (Nat.zero_le _)
    intro u hu
    apply ite_eq_right
    intro M
    have W:=matchRatio v hx Y M.2
    unfold r at Z
    rw [W,mul_div_cancel_right₀ _ D] at Z
    exact (mem_units.mp hu) Z
  rw [sum_eq_single_of_mem r (mem_units.mpr Z)]
  · split
    next M=>
      have R:=matchRatio v hx Y M.2
      have K:=mul_ne_zero Z D
      have W:f (put l y)≠f (put i x):=sub_ne_zero.mp (by rw [R];exact K)
      rw [ite_eq_left (cond _ (put_lt l Y) W)]
    exact Nat.zero_le _
  · intro u _ ur
    apply ite_eq_right
    intro M
    apply ur
    unfold r
    rw [matchRatio v hx Y M.2,mul_div_cancel_right₀ _ D]
#print axioms crossBound

end Depth

end Torus.Pencil.Arbor
