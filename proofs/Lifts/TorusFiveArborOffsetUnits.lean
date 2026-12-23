import TorusFiveArborWordMaximum
namespace Torus.Compression.Sums
open Finset
open scoped Classical Pointwise
variable {p a b c k t q h r m n d:ℕ} [Fact p.Prime]
variable {A B C:Finset (Word p k)} {x y z v:Word p k} {i j:Fin k} {α β γ:ZMod p}

theorem Fit.smaller (H:Fit p k a b c) (X:m≤a) (Y:n≤b) (Z:r≤c):Fit p k m n r:=by
  intro u U v V w W
  exact H _ (mem_start.mpr ((mem_start.mp U).trans_le X))
    _ (mem_start.mpr ((mem_start.mp V).trans_le Y))
    _ (mem_start.mpr ((mem_start.mp W).trans_le Z))

def units (p h n:ℕ):ℕ:=(n+p^h-1)/p^h

theorem units_le:units p h a≤b ↔ a≤p^h*b:=by
  have P:0<p^h:=pow_pos (Fact.out:p.Prime).pos _
  rw [units,←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul P,Nat.succ_mul,mul_comm b]
  omega

theorem units_zero:units p h 0=0:=Nat.eq_zero_of_le_zero (units_le.mpr (by simp))

theorem units_pos:0<units p h a ↔ 0<a:=by
  rw [←not_le,units_le,mul_zero,not_le]

theorem units_sum (f:ZMod p→ℕ):
    units p h (∑i,f i)≤∑i,units p h (f i):=by
  rw [units_le,mul_sum]
  exact sum_le_sum fun _ _=>units_le.mp le_rfl

theorem units_sub (P:0<a):
    units p h a-1=(a-1)/p^h:=by
  have L:a+p^h-1=a-1+p^h:=by omega
  rw [units,L,Nat.add_div_right _ (pow_pos (Fact.out:p.Prime).pos _),Nat.add_sub_cancel]

theorem units_rounded (H:Rounded p k (units p h a) b c) (P:0<a):
    ∃d<k,(a-1)/p^(h+d)+(b-1)/p^d+(c-1)/p^d+2≤p^(k-d):=by
  obtain ⟨d,D,W⟩:=H
  rw [units_sub P,Nat.div_div_eq_div_mul,←pow_add] at W
  exact ⟨d,D,W⟩

#print axioms units_rounded

end Torus.Compression.Sums
