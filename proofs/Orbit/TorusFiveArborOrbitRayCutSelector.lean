import TorusFiveArborOrbitRayCutSquare
namespace Torus.ArcHeight
open Finset Cutoff Indicator
variable {a b d m n k p q t j r l h s u v T:ℕ}


theorem top_square (Q:q.Prime) (O:2<q) (P:p.Prime) (gap:q<p)
    (B:tau (q*p) (q^2*p^2)=2*(q*p)) (hn:0<n):
    2*(q*p)≤tau (q*p) n ↔ q^2*p^2∣n:=by
  have C:=(Nat.coprime_primes Q P).mpr gap.ne
  simpa only [pow_one] using top_iff Q Nat.one_pos P (O.trans gap) C
    (show (exactFormula (q^1)).factorization q=2 by
      rw [pow_one,formula_odd_prime _ Q O,Nat.factorization_pow_self Q])
    (by rwa [pow_one]) hn

theorem plane_suffices (Q:q.Prime) (O:2<q) (P:p.Prime) (gap:q<p)
    (B:tau (q*p) (q^2*p^2)=2*(q*p)):
    SetPeriod (q*p) T ↔ Period (q*p) (q*(p+1)) T:=by
  have C:=(Nat.coprime_primes Q P).mpr gap.ne
  have X:=two_levels (T:=T) Q Nat.one_pos P (O.trans gap) C
    (by rw [pow_one];exact sparse_prime Q gap)
  rw [pow_one] at X
  rw [X]
  refine ⟨And.right,fun H=>⟨⟨H.1,fun n N=>?_⟩,H⟩⟩
  rw [top_square Q O P gap B (Nat.add_pos_left N _),top_square Q O P gap B N]
  exact (Nat.dvd_add_iff_left (plane_powers Q O P gap H)).symm

theorem separated (Q:q.Prime) (O:2<q) (P:p.Prime) (L:2*q≤p):
    SetPeriod (q*p) T ↔ Period (q*p) (q*(p+1)) T:=by
  have C:=(Nat.coprime_primes Q P).mpr (by omega)
  apply plane_suffices Q O P (by omega)
  simpa only [pow_one] using full_large Q P (by omega) C
    (show 2*q^1≤p by rwa [pow_one]) (show tau (q^1) (q^2)=2*q^1 by
      rw [pow_one,full_square Q O])

theorem square_fails (Q:q.Prime) (O:2<q) (P:p.Prime) (gap:q<p)
    (B:tau (q*p) (q^2*p^2)≠2*(q*p)):
    SetPeriod (q*p) T ↔ Period (q*p) (2*(q*p)) T:=by
  have C:=(Nat.coprime_primes Q P).mpr gap.ne
  have K:=P.one_lt.trans_le (Nat.le_mul_of_pos_left _ Q.pos)
  refine ⟨fun F=>of_period ((setPeriod_iff K).mp F) _,fun H=>?_⟩
  have L:p<2*q:=by
    by_contra! L
    apply B
    simpa only [pow_one] using full_large Q P (O.trans gap) C
      (show 2*q^1≤p by rwa [pow_one]) (show tau (q^1) (q^2)=2*q^1 by
        rw [pow_one,full_square Q O])
  simpa only [pow_one] using recover_top Q Nat.one_pos P (O.trans gap) C
    (by rw [pow_one];exact sparse_prime Q gap)
    (show (exactFormula (q^1)).factorization q=2 by
      rw [pow_one,formula_odd_prime _ Q O,Nat.factorization_pow_self Q])
    (Or.inr ⟨by rwa [pow_one],by nlinarith⟩) (T:=T) (by rwa [pow_one])

end Torus.ArcHeight
