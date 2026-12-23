import TorusFiveArborPoolApart
namespace Torus.Compression.Sums
open Finset
open scoped Classical Pointwise
variable {p a b c k t q h r m n d:ℕ} [Fact p.Prime]
variable {A B C:Finset (Word p k)} {x y z v:Word p k} {i j:Fin k} {α β γ:ZMod p}

namespace Radix
variable {x₀ y₀ z₀ t₀:ℤ}

theorem half (P:Odd p) (L:0<d) (D:d≤k) (H:p^k≤2*b+1):
    p^(k-d)≤2*((b-1)/p^d)+1:=by
  have B:2≤p^d:=le_trans (Fact.out:p.Prime).two_le
    (by simpa only [pow_one] using Nat.pow_le_pow_right (Fact.out:p.Prime).pos (show 1≤d from L))
  have T:b≤((b-1)/p^d+1)*p^d:=by
    have X:=Nat.mod_lt (b-1) (show 0<p^d by omega)
    have J:=Nat.div_add_mod (b-1) (p^d)
    rw [Nat.succ_mul,mul_comm _ (p^d)]
    omega
  have K:p^(k-d)≤2*((b-1)/p^d+1):=by
    by_contra! R
    have U:=Nat.mul_le_mul_right (p^d) R
    rw [Nat.succ_mul,mul_assoc,←pow_add,Nat.sub_add_cancel D] at U
    omega
  obtain ⟨z,Z⟩:=P.pow (n:=k-d)
  omega

theorem packed (P:Odd p) (_X:0<a) (Y:p^k≤2*b+1) (Z:p^k≤2*c+1)
    (Q:Rounded p k (units p h a) b c):a≤p^h*2:=by
  obtain ⟨d,D,W⟩:=Q
  apply units_le.mp
  by_cases L:0<d
  · have U:=half P L D.le Y
    have V:=half P L D.le Z
    have:=Nat.zero_le ((units p h a-1)/p^d)
    omega
  rw [show d=0 by omega,pow_zero,Nat.div_one,Nat.div_one,Nat.div_one,Nat.sub_zero] at W
  omega

theorem long (P:Odd p) (M:5≤p^k) (X:p^k≤a+1) (Y:p^k≤2*b+1) (Z:p^k≤2*c+1)
    (Q:Rounded p k (units p h a) b c):k≤h:=by
  have V:=packed P (by omega:0<a) Y Z Q
  by_contra! T
  have K:=Nat.pow_le_pow_right (Fact.out:p.Prime).pos T
  have I:3≤p:=by
    have:=(Fact.out:p.Prime).two_le
    obtain ⟨y,Y⟩:=P
    omega
  have:=Nat.mul_le_mul_left (p^h) I
  rw [pow_succ] at K
  omega

#print axioms long

end Radix

end Torus.Compression.Sums
