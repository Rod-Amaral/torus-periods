import TorusFiveArborRadixStep
namespace Torus.Compression.Sums
open Finset
open scoped Classical Pointwise
variable {p a b c k t q h r m n d:ℕ} [Fact p.Prime]
variable {A B C:Finset (Word p k)} {x y z v:Word p k} {i j:Fin k} {α β γ:ZMod p}

namespace Radix
variable {x₀ y₀ z₀ t₀:ℤ}

def cut (p k a b c:ℕ):Prop:=∃d<k,a/p^d+b/p^d+c/p^d+2≤p^(k-d)

omit [Fact p.Prime] in
theorem split_cut:cut p (k+1) a b c ↔
    cut p k (a/p) (b/p) (c/p) ∨ raw p (k+1) a b c<0:=by
  constructor
  · rintro ⟨_|d,D,W⟩
    · right
      rw [pow_zero,Nat.div_one,Nat.div_one,Nat.div_one,Nat.sub_zero] at W
      rw [raw,←Int.natCast_pow]
      omega
    left
    refine ⟨d,by omega,?_⟩
    rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,←pow_succ']
    simpa only [Nat.succ_sub_succ_eq_sub] using W
  rintro (⟨d,D,W⟩|W)
  · refine ⟨d+1,by omega,?_⟩
    rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,←pow_succ'] at W
    simpa only [Nat.succ_sub_succ_eq_sub] using W
  refine ⟨0,by omega,?_⟩
  rw [raw,←Int.natCast_pow] at W
  simp only [pow_zero,Nat.div_one,Nat.sub_zero]
  omega

theorem signs (k a b c:ℕ):
    (gap p k a b c=0 → raw p k a b c=0) ∧
    (0<gap p k a b c → 0<raw p k a b c) ∧
    (cut p k a b c ↔ gap p k a b c<0):=by
  induction k generalizing a b c with
  | zero=>
    simp only [gap,cost,limit,cut,raw,pow_zero]
    omega
  | succ k ih=>
    obtain ⟨A,B,C⟩:=ih (a/p) (b/p) (c/p)
    rw [split_cut,C,raw_succ,gap_succ]
    have I:=interval (p:=p) (a:=a) (b:=b) (c:=c)
    rcases lt_trichotomy (gap p k (a/p) (b/p) (c/p)) 0 with T|T|T
    · have R:=(bounds I.1 I.2).1 T
      omega
    · rw [A T,T,mul_zero,zero_add,mul_zero,zero_add]
      omega
    have R:=(bounds I.1 I.2).2 T
    have S:=(bounds I.1 I.2).2 (B T)
    omega

#print axioms signs

end Radix

end Torus.Compression.Sums
