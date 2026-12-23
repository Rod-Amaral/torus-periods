import TorusFiveArborOrbitRayCutDecompose
namespace Torus.ArcHeight
open Finset Cutoff Indicator
variable {a b d m n k p q t j r l h s u v T:ℕ}


theorem power_bound (Q:q.Prime) (O:2<q) (P:p.Prime) (gap:q<p)
    (L:2*p≤q^2):(exactFormula (q*p)).factorization q≤3:=by
  have K:=P.one_lt.trans_le (Nat.le_mul_of_pos_left _ Q.pos)
  have C:=(Nat.coprime_primes Q P).mpr gap.ne
  apply (resolved_iff K (Nat.mem_primeFactors.mpr ⟨Q,dvd_mul_right ..,by omega⟩)).mpr
  intro n N W
  have V:=low_collision Q Nat.one_pos P.pos C.symm N
    (show tau (q^1) (q^2)=2*q^1 by rw [pow_one,full_square Q O])
    (k:=1) ((tau_bound ..).trans L) W
  rw [pow_one,mul_comm p q] at V
  exact ⟨q,1,p,Q,Nat.one_pos,P.pos,C.symm,by rw [pow_one,mul_comm],by rwa [pow_one]⟩

theorem cube_below (Q:q.Prime) (O:5≤q) (P:p.Prime) (gap:q<p)
    (B:tau (q*p) (q^2*p^2)≠2*(q*p)):
    exactFormula (q*p)=(q*p)^3:=by
  have C:=(Nat.coprime_primes Q P).mpr gap.ne
  have Y:2<q:=by omega
  have L:p<2*q:=by
    by_contra! L
    apply B
    simpa only [pow_one] using full_large Q P (Y.trans gap) C
      (show 2*q^1≤p by rwa [pow_one]) (show tau (q^1) (q^2)=2*q^1 by
        rw [pow_one,full_square Q Y])
  have X:=(q_index (k:=2) Q Nat.one_pos P (Y.trans gap) C)
  rw [pow_one] at X
  have J:¬(exactFormula (q*p)).factorization q≤2:=fun F=>B (X.mp F).2
  have E:(exactFormula (q*p)).factorization q=3:=le_antisymm
    (power_bound Q Y P gap (by nlinarith)) (by omega)
  have D:=odd_decompose Q Y P gap
  rw [ite_eq_right B,E,←mul_pow] at D
  exact D

theorem plane_cube (Q:q.Prime) (O:2<q) (P:p.Prime) (gap:q<p) (V:p+1≤q^2):
    tau (q*p) (q^3*p)=q*(p+1):=by
  let _ : Fact q.Prime:=⟨Q⟩
  have C:=(Nat.coprime_primes Q P).mpr gap.ne
  have B:=Transfer.product p p 1 2 1 Nat.one_pos P.pos P.pos (C.symm.mul_left C.symm)
    (by rw [plane _ P (O.trans gap)];exact V)
    (show tau (q^1) (q^2)=2*q^1 by rw [pow_one,full_square Q O])
  rw [pow_one,plane _ P (O.trans gap),mul_comm p q,mul_comm p (q^(2+1))] at B
  exact B

theorem two_comparisons (Q:q.Prime) (O:5≤q) (P:p.Prime) (gap:q<p) (V:p+1≤q^2):
    exactFormula (q*p)=if tau (q*p) (q^2*p^2)=2*(q*p) then
      (if tau (q*p) (q^2*p)=q*(p+1) then (q*p)^2 else q^3*p^2) else (q*p)^3:=by
  split_ifs with B D
  · obtain ⟨k,Y,R,H⟩:=odd_at_square Q (by omega) P gap B
    rw [R,le_antisymm ((H _).mp D) Y,mul_pow]
  · obtain ⟨k,Y,R,H⟩:=odd_at_square Q (by omega) P gap B
    have :=mt (H 2).mpr D
    have :=(H 3).mp (plane_cube Q (by omega) P gap V)
    rwa [show k=3 by omega] at R
  exact cube_below Q O P gap B

end Torus.ArcHeight
