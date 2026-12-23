import TorusFiveArborOffsetWalk
namespace Torus.Compression.Sums
open Finset
open scoped Classical Pointwise
variable {p a b c k t q h r m n d:ℕ} [Fact p.Prime]
variable {A B C:Finset (Word p k)} {x y z v:Word p k} {i j:Fin k} {α β γ:ZMod p}

namespace Scale
variable {u v w:ℕ}

def near (m q:ℕ):ℕ:=(m*q+m)/base m
def size (p h k r:ℕ):ℕ:=near (p^h) (p^r)*p^(k-r)

theorem low (H:(m*q)%base m≤m):
    near m q*base m≤m*q:=by
  have P:0<base m:=Nat.succ_pos _
  have K:=Nat.div_add_mod (m*q) (base m)
  have S:near m q<(m*q)/base m+1:=by
    rw [near,Nat.div_lt_iff_lt_mul P,Nat.succ_mul,mul_comm _ (base m)]
    unfold base at *
    omega
  exact (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ S)).trans (Nat.div_mul_le_self _ _)

theorem high (H:m<(m*q)%base m):
    m*q≤near m q*base m:=by
  have P:0<base m:=Nat.succ_pos _
  have K:=Nat.div_add_mod (m*q) (base m)
  have S:(m*q)/base m+1≤near m q:=by
    rw [near,Nat.le_div_iff_mul_le P,Nat.succ_mul,mul_comm _ (base m)]
    unfold base at *
    omega
  have V:=Nat.mul_le_mul_right (base m) S
  rw [Nat.succ_mul,mul_comm _ (base m)] at V
  have:=Nat.mod_lt (m*q) P
  omega

theorem up (H:(m*q)%base m≤m) (c:ℕ):near m q*c≤near m (q*c):=by
  have V:=Nat.mul_le_mul_right c (low H)
  rw [mul_right_comm] at V
  conv => rhs; unfold near
  rw [Nat.le_div_iff_mul_le (show 0<base m from Nat.succ_pos _),←mul_assoc]
  exact V.trans (Nat.le_add_right _ _)

theorem down (H:m<(m*q)%base m) (c:ℕ):near m (q*c)≤near m q*c:=by
  have V:=Nat.mul_le_mul_right c (high H)
  rw [mul_right_comm (near m q) (base m)] at V
  rw [←Nat.lt_succ_iff,near,Nat.div_lt_iff_lt_mul
    (show 0<base m from Nat.succ_pos _),Nat.succ_mul,←mul_assoc]
  unfold base at *
  omega

#print axioms up
#print axioms down

end Scale

end Torus.Compression.Sums
