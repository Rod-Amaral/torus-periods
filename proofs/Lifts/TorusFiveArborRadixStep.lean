import TorusFiveArborOffsetEqual
namespace Torus.Compression.Sums
open Finset
open scoped Classical Pointwise
variable {p a b c k t q h r m n d:ℕ} [Fact p.Prime]
variable {A B C:Finset (Word p k)} {x y z v:Word p k} {i j:Fin k} {α β γ:ZMod p}

namespace Radix
variable {x₀ y₀ z₀ t₀:ℤ}

def cost (p:ℕ):ℕ→ℕ→ℤ
  | 0,a=>a
  | k+1,a=>2*p*cost p k (a/p)+↑(a%p:ℕ)

def limit (p:ℕ):ℕ→ℤ
  | 0=>0
  | k+1=>2*p*limit p k+(p-1:ℤ)

def gap (p k a b c:ℕ):ℤ:=cost p k a+cost p k b+cost p k c-limit p k
def raw (p k a b c:ℕ):ℤ:=(a:ℤ)+b+c+1-(p:ℤ)^k
def error (p a b c:ℕ):ℤ:=↑(a%p:ℕ)+↑(b%p:ℕ)+↑(c%p:ℕ)-(p-1:ℤ)

omit [Fact p.Prime] in
theorem gap_succ:gap p (k+1) a b c=2*p*gap p k (a/p) (b/p) (c/p)+error p a b c:=by
  simp only [gap,cost,limit,error]
  ring

omit [Fact p.Prime] in
theorem raw_succ:raw p (k+1) a b c=p*raw p k (a/p) (b/p) (c/p)+error p a b c:=by
  have E (i:ℕ):(p:ℤ)*↑(i/p:ℕ)+↑(i%p:ℕ)=i:=by exact_mod_cast Nat.div_add_mod i p
  simp only [raw,error,pow_succ]
  linear_combination -E a-E b-E c

theorem interval:-(p:ℤ)<error p a b c ∧ error p a b c<2*p:=by
  have P:=(Fact.out:p.Prime).pos
  have A:=Nat.mod_lt a P
  have B:=Nat.mod_lt b P
  have C:=Nat.mod_lt c P
  unfold error
  omega

theorem bounds (H:-(p:ℤ)<t₀) (I:t₀<2*p):
    (x₀<0 → 2*p*x₀+t₀<0) ∧ (0<x₀ → 0<2*p*x₀+t₀ ∧ 0<p*x₀+t₀):=by
  have P:0<(p:ℤ):=by exact_mod_cast (Fact.out:p.Prime).pos
  constructor
  · intro N
    have V:=mul_le_mul_of_nonneg_left (show x₀≤ -1 by omega) P.le
    rw [mul_neg_one] at V
    rw [mul_assoc]
    omega
  intro N
  have V:=mul_le_mul_of_nonneg_left (show 1≤x₀ by omega) P.le
  rw [mul_one] at V
  rw [mul_assoc]
  omega

#print axioms raw_succ

end Radix

end Torus.Compression.Sums
