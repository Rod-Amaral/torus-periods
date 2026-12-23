import TorusFiveInterleaveMax
namespace Torus.Interleave
open Digits
variable {a p k t j x y z r s n e g v w : ℕ} {f:ℕ → ℤ}

def MaxShift (m D L:ℕ) : Prop :=
  0<L ∧ ∀ k:ℕ,0<k → (HasSet m (D*k) (2*m) ↔ HasSet m (D*(k+L)) (2*m))

theorem sample {D L:ℕ} (ha:0<a) (hr:0<r) (co:Nat.Coprime 2 D) (pos:0<D)
    (yes:tau (2^a*r) (2^(2*a-1)*D)=2*(2^a*r)) :
    MaxShift (2^a*r) D L ↔ 0<L ∧ 2^(2*a-1)∣L := by
  let H := 2^(2*a-1)
  have iff (j:ℕ) (hj:0<j) : HasSet (2^a*r) (D*j) (2*(2^a*r)) ↔ H∣j := by
    rw [reaches ha hr (Nat.mul_pos pos hj) pos yes co (dvd_mul_right D j)]
    exact ⟨(co.pow_left _).dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h _⟩
  constructor
  · rintro ⟨hl,step⟩
    have hh : 0<H := by unfold H;positivity
    have v := step H hh
    rw [iff H hh,iff (H+L) (by omega)] at v
    exact ⟨hl,(Nat.dvd_add_right (dvd_refl H)).mp (v.mp (dvd_refl H))⟩
  rintro ⟨hl,d⟩
  refine ⟨hl,?_⟩
  intro k hk
  rw [iff k hk,iff (k+L) (by omega)]
  exact (Nat.dvd_add_left d).symm

theorem sample_odd {L:ℕ} (ha:0<a) (hr:0<r) (odd:Nat.Coprime 2 r) :
    MaxShift (2^a*r) (budget r) L ↔ 0<L ∧ 2^(2*a-1)∣L :=
  sample ha hr (odd.pow_right _) (Nat.pow_pos hr) (any_odd hr odd ha)

theorem sample_prime {L:ℕ} (ha:0<a) (hp:p.Prime) (odd:2<p) :
    MaxShift (2^a*p) (p^(Nat.clog 2 p+2)) L ↔ 0<L ∧ 2^(2*a-1)∣L :=
  sample ha hp.pos (((Nat.coprime_primes Nat.prime_two hp).mpr odd.ne).pow_right _)
    (Nat.pow_pos hp.pos) (full hp odd ha)

#print axioms sample_odd
#print axioms sample_prime
end Torus.Interleave
