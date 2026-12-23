import TorusFiveArborOffsetExact
namespace Torus.Compression.Sums
open Finset
open scoped Classical Pointwise
variable {p a b c k t q h r m n d:ℕ} [Fact p.Prime]
variable {A B C:Finset (Word p k)} {x y z v:Word p k} {i j:Fin k} {α β γ:ZMod p}

namespace Scale
variable {u v w:ℕ}

def base (m:ℕ):ℕ:=2*m+1
def rem (p h r:ℕ):ℕ:=p^r%base (p^h)

theorem reduce (m q:ℕ):(2*((m*q)%base m)+q%base m) % base m=0:=by
  have Q:=((Nat.mod_modEq (m*q) (base m)).mul_left 2).add (Nat.mod_modEq q (base m))
  rw [←mul_assoc,←Nat.succ_mul] at Q
  exact Nat.modEq_zero_iff_dvd.mp (Q.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))) |>.elim (fun i E=>by rw [E,Nat.mul_mod_right])

theorem odd_step (H:q%base m%2=1):
    2*((m*q)%base m)+q%base m=base m:=by
  have K:=reduce m q
  have X:=Nat.mod_lt (m*q) (show 0<base m by unfold base;omega)
  have Y:=Nat.mod_lt q (show 0<base m by unfold base;omega)
  obtain ⟨c,C⟩:=Nat.dvd_of_mod_eq_zero K
  have B:c<3:=by
    by_contra! L
    have:=Nat.mul_le_mul_left (base m) L
    omega
  interval_cases c <;>norm_num at C <;>omega

theorem even_step (P:0<q%base m) (H:q%base m%2=0):
    m<(m*q)%base m:=by
  have K:=reduce m q
  have Y:=Nat.mod_lt q (show 0<base m by unfold base;omega)
  obtain ⟨c,C⟩:=Nat.dvd_of_mod_eq_zero K
  by_contra! T
  have B:c<2:=by
    by_contra! L
    have:=Nat.mul_le_mul_left (base m) L
    unfold base at *
    omega
  unfold base at *
  interval_cases c <;>norm_num at C <;>omega

def delta (p h r:ℕ):ℤ:=3*(rem p h r:ℤ)-(base (p^h):ℤ)

omit [Fact p.Prime]

theorem parity : (2:ℤ)∣delta p h r ↔ rem p h r%2=1:=by
  simp only [delta,base,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  omega

theorem step (H:(2:ℤ)∣delta p h r):
    2*delta p h (h+r)= -delta p h r ∧ 0<rem p h (h+r):=by
  have S:2*rem p h (h+r)+rem p h r=base (p^h):=by
    rw [rem,pow_add]
    exact odd_step (parity.mp H)
  have T:rem p h r<base (p^h):=Nat.mod_lt _ (Nat.succ_pos _)
  unfold delta
  omega

#print axioms step

end Scale

end Torus.Compression.Sums
