import TorusFiveArborOrbitRayBandPairs
namespace Torus.Cutoff
open Finset
variable {a b d m n k p q t j r l h:ℕ}


open Digits

theorem upper_clip_factor (hm:1<m) (P:p.Prime) (large:2*m<p)
    (lo:m*(p+1)≤h) (hi:h<2*(m*p))
    (base:∀u,Clip m (h/p) u ↔ 0<u ∧ k∣u):
    Clip (m*p) h r ↔ 0<r ∧ p^2*k∣r:=by
  constructor
  · intro V
    obtain ⟨D,Y⟩:=(clip_recursive hm P large lo hi).mp V
    refine ⟨V.1,?_⟩
    have :=Nat.mul_dvd_mul_left (p^2) ((base _).mp Y).2
    rwa [Nat.mul_div_cancel' D] at this
  rintro ⟨D,s,rfl⟩
  rw [mul_assoc,clip_lift hm P large lo,base]
  rw [mul_assoc] at D
  exact ⟨Nat.pos_of_mul_pos_left D,dvd_mul_right ..⟩

theorem trivial_clip (M:2*m≤h):Clip m h r ↔ 0<r ∧ 1∣r:=by
  refine ⟨fun H=>⟨H.1,one_dvd _⟩,fun H=>⟨H.1,fun n _=>?_⟩⟩
  have :=tau_bound m n
  have :=tau_bound m (n+r)
  omega

theorem clip_binary (B:h<4):Clip 2 h r ↔ 0<r ∧ 2∣r:=by
  have H:SetPeriod 2 2:=by
    rw [period_iff_formula_dvd (by decide),show exactFormula 2=2 from formula_binary 1 (by decide)]
    decide
  constructor
  · intro V
    have A:tau 2 2=4:=by
      have T:=power_full_iff (b:=1) Nat.prime_two (by decide:0<1)
      rw [formula_binary 1 (by decide),Nat.factorization_pow_self Nat.prime_two] at T
      exact T.mpr le_rfl
    have D:=(V.observe B).cross (by decide:1<2) (by decide:0<1) Nat.prime_two
      (by rw [one_column (by decide:0<2)];decide) A.ge
    refine ⟨V.1,?_⟩
    rw [←pow_one (2:ℕ)]
    exact (Nat.prime_two.pow_dvd_iff_le_factorization V.1.ne').mpr (by omega)
  intro V
  exact (Clip.of_full (by decide) H h).mul V.1 V.2

theorem clip_pair_low (P:p.Prime) (big:17≤p) (B:h<2*(p+1)):
    Clip (2*p) h r ↔ 0<r ∧ 2^(Nat.clog 2 (p+1))*p^2∣r:=by
  have H:SetPeriod (2*p) (2^(Nat.clog 2 (p+1))*p^2):=by
    rw [twice_prime_iff P,twicePeriod,ite_eq_right (by omega:p≠3),
      ite_eq_right (by omega:¬p≤5),ite_eq_right (by omega:¬p≤7),
      ite_eq_right (by omega:¬p≤13)]
    exact ⟨by positivity,dvd_rfl⟩
  exact ((Clip.of_full (by omega) H _).comparison B (pair_level P big).2).2 r

theorem clip_pair_high (P:p.Prime) (big:17≤p) (B:2*(p+1)≤h) (C:h<4*p):
    Clip (2*p) h r ↔ 0<r ∧ p^2*2∣r:=
  upper_clip_factor (by decide) P (by omega) B (by omega)
    (fun _=>clip_binary ((Nat.div_lt_iff_lt_mul P.pos).mpr C))

end Torus.Cutoff
