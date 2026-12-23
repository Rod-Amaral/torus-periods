import TorusFiveArborBranchPeel
namespace Torus.Mirror.Spin.Mixing
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z v w α β : ZMod p} {D:Curve p}

variable {f g:ZMod p→ZMod p} {q j:ℕ} {U R:ZMod p→Point}

open Torus.TwoRows
variable {c s l:ℕ}

namespace Branch
variable {h a₁ b₁ u₁ t₁:ℕ}

open scoped Nat

theorem bounded (D:d<p) (V:p≤c*(d+1)) (M:0<m) (N:0<n)
    (K:m.primeFactors.card≤k):
    Thins p m n (slots c m n) (m.primeFactors.card*d):=by
  induction k generalizing m n with
  | zero=>
    have B:=(Nat.primeFactors_eq_empty.mp (card_eq_zero.mp
      (show m.primeFactors.card=0 by omega))).resolve_left M.ne'
    subst m
    simpa [slots] using identity (p:=p) n
  | succ k ih=>
    by_cases J:1<m
    · obtain ⟨q,a,r,Q,A,R,C,E,T⟩:=factors J
      have L:=ih R (Nat.ordCompl_pos q N.ne') (by omega)
      have F₁:=power Q (Nat.pow_pos Q.pos (n:=a)) (dvd_pow_self _ A.ne') D V (n.factorization q)
      obtain ⟨U,B⟩:=divide Q C N a
      have Z:=F₁.product U L
      rw [B,←step Q A C,E] at Z
      rw [T,Nat.succ_mul,add_comm]
      exact Z
    exact ih M N (by
      have:m=1:=by omega
      simp [this])

theorem all (D:d<p) (V:p≤c*(d+1)) (M:0<m) (N:0<n):
    Thins p m n (slots c m n) (m.primeFactors.card*d):=
  bounded D V M N le_rfl

theorem rules (C:0<c) (M:0<m) (N:0<n):
    Thins p m n (slots c m n) (m.primeFactors.card*((p-1)/c)):=by
  have E:=(Tree.prime p).pos
  have T:=Nat.div_add_mod (p-1) c
  have L:=Nat.mod_lt (p-1) C
  apply all _ _ M N
  · exact (Nat.div_le_self _ _).trans_lt (by omega)
  rw [mul_add,mul_one]
  omega

#print axioms all
#print axioms rules

end Branch

end
end Torus.Mirror.Spin.Mixing
