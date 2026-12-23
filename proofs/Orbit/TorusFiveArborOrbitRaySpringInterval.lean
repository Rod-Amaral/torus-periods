import TorusFiveArborOrbitRaySpringExamples
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}

variable {b₀ b₁ u₀ v₀ w₀ h₀ t₀ x₀ y₀ z₀ k₀ D A K:ℕ} {S:Finset ℕ}

open Duplex


theorem power_level (Q:q.Prime) (M:p+1≤q^a) (H:q^a<q*(p+1)):
    Nat.clog q (p+1)=a:=by
  refine le_antisymm ((Nat.clog_le_iff_le_pow Q.one_lt).mpr M) ?_
  by_contra! L
  have E:=Nat.pow_le_pow_right Q.pos (show Nat.clog q (p+1)+1≤a from L)
  rw [pow_succ'] at E
  exact H.not_ge ((Nat.mul_le_mul_left q (Nat.le_pow_clog Q.one_lt _)).trans E)

theorem spring_interval (P:p.Prime) (J:inside (3*3^b) (2^(a+1)))
    (Y:16384≤2^(a+1)/3) (I:2^(a+1)/3<p)
    (H:3072*(p-2^(a+1)/3)≤2^(a+1)/3):
    2*2^Duplex.lo p<3*(p+1) ∧ 2^Duplex.lo p+2*3^mid p<4*(p+1) ∧
    IsLeast {r|SetPeriod (6*p) r} (baseHeight p*6*p^2):=by
  unfold inside at J
  rw [pow_succ'] at J Y I H
  have M:Duplex.lo p=a:=power_level Nat.prime_two (by omega) (by omega)
  have G:mid p=b:=power_level Nat.prime_three (by omega) (by omega)
  refine ⟨by rw [M];omega,by rw [M,G];omega,spring_set (d:=3*(p+1)-2*2^a-1) P (by omega) ?_ (Or.inl ?_)⟩ <;> rw [M] <;> try rw [G]
  all_goals omega

end Torus.High
