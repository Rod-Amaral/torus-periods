import TorusFiveArborOrbitRayBandParts
namespace Torus.Cutoff
open Finset
variable {a b d m n k p q t j r l h:ℕ}

open Digits Ovals Extension
variable {S T s u v e w:ℕ}


theorem compressed_tests (P:p.Prime) (hm:1<m) (large:2*m<p)
    (L:∀q∈m.primeFactors,Linear.Range q p):
    SetPeriod (m*p) T ↔
      Period (m*p) (m*(p+1)) T ∧
      ∀q∈m.primeFactors,∀u:ℕ,q^(Nat.clog q (p+1))<u →
        u≤ordCompl[q] m*(p+1) → Period (m*p) (ordProj[q] m*u) T:=by
  have K:=hm.trans_le (Nat.le_mul_of_pos_right _ P.pos)
  refine ⟨fun R=>⟨of_period ((setPeriod_iff K).mp R) _,
    fun _ _ _ _ _=>of_period ((setPeriod_iff K).mp R) _⟩,?_⟩
  rintro ⟨F,W⟩
  apply from_parts K F.1
  rw [Nat.primeFactors_mul (by omega) P.ne_zero,P.primeFactors]
  intro q hq
  rcases mem_union.mp hq with M|M
  · exact compressed_part P M large (L q M) F (W q M)
  have :=mem_singleton.mp M
  subst q
  obtain ⟨q,Q,V⟩:=Nat.exists_prime_and_dvd (by omega:m≠1)
  have H:=Nat.mem_primeFactors.mpr ⟨Q,V,by omega⟩
  have D:=peak_square P hm large H (L q H) F
  have P₁:p∈(m*p).primeFactors:=Nat.mem_primeFactors.mpr ⟨P,dvd_mul_left ..,(by omega:0<m*p).ne'⟩
  have Y:(m*p).factorization p=1:=by
    rw [Nat.factorization_mul (by omega) P.ne_zero,add_apply,
      Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt
        (by omega:0<m) (by omega:m<p)),P.factorization_self]
  have C:2*ordCompl[p] (m*p)≤p:=by
    rw [Y,pow_one,Nat.mul_div_cancel _ P.pos];omega
  rw [transfer_power K P₁ C,Y,pow_one,formula_odd_prime p P (by omega),Nat.factorization_pow_self P]
  exact (P.pow_dvd_iff_le_factorization F.1.ne').mp D

theorem compressed_clip (P:p.Prime) (hm:1<m) (large:2*m<p)
    (L:∀q∈m.primeFactors,Linear.Range q p)
    (lo:h<m*(p+1))
    (small:∀q∈m.primeFactors,h<ordProj[q] m*(q^(Nat.clog q (p+1))+1)):
    Clip (m*p) h T ↔ SetPeriod (m*p) T:=by
  refine ⟨fun F=>(compressed_tests P hm large L).mpr ⟨F.observe lo,?_⟩,
    fun H=>Clip.of_full (hm.trans_le (Nat.le_mul_of_pos_right _ P.pos)) H h⟩
  exact fun q H _ V _=>F.observe ((small q H).trans_le
    (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt V)))

theorem twice_plane_clip (P:p.Prime) (hm:1<m) (large:2*m<p)
    (L:∀q∈m.primeFactors,Linear.Range q p):
    Clip (m*p) (2*p+1) T ↔ SetPeriod (m*p) T:=by
  apply compressed_clip P hm large L
  · have :=Nat.mul_le_mul_right (p+1) (show 2≤m by omega)
    omega
  intro q h
  obtain ⟨Q,D,H⟩:=Nat.mem_primeFactors.mp h
  have Y:2≤ordProj[q] m:=Q.two_le.trans
    (Nat.le_self_pow (Q.factorization_pos_of_dvd H D).ne' _)
  have U:=Nat.le_pow_clog Q.one_lt (p+1)
  have :=Nat.mul_le_mul_right (q^Nat.clog q (p+1)+1) Y
  omega

end Torus.Cutoff
