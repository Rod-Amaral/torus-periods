import TorusFiveArborOrbitRayBandPeakAny
namespace Torus.Cutoff
open Finset
variable {a b d m n k p q t j r l h:ℕ}

open Digits Ovals Extension
variable {S T s u v e w:ℕ}


theorem projected_height (P:p.Prime) (M:q∈m.primeFactors)
    (L:Linear.Range q p) (S:0<s) (QX:q.Coprime s) (PX:p.Coprime s)
    (F:m*(p+1)≤tau (m*p) (s*q^b*p)):
    component m q + (Nat.clog q (p+1)-1)≤b:=by
  obtain ⟨Q,D,H⟩:=Nat.mem_primeFactors.mp M
  have B:=Nat.ordCompl_pos q H
  have Y:=Q.factorization_pos_of_dvd H D
  have A:=Nat.ordProj_pos m q
  have K:ordCompl[q] m*ordProj[q] m=m:=Nat.div_mul_cancel (Nat.ordProj_dvd m q)
  have Z:ordProj[q] m*p*ordCompl[q] m=m*p:=by rw [mul_comm _ (ordCompl[q] m),←mul_assoc,K]
  have V:=tau_mul_upper (Nat.mul_pos A P.pos)
    (Nat.mul_pos (Nat.mul_pos S (Nat.pow_pos Q.pos (n:=b))) P.pos) B
  have C:=(QX.pow_left (m.factorization q)).mul_left PX
  rw [Z,show s*q^b*p=q^b*p*s by ring,strip _ _ _ (Nat.mul_pos A P.pos)
    (Nat.mul_pos (Nat.pow_pos Q.pos) P.pos) S
    (C.mul_left ((QX.pow_left b).mul_left PX))] at V
  rw [show s*q^b*p=q^b*p*s by ring] at F
  have G:=F.trans V
  rw [show m*(p+1)=ordCompl[q] m*(ordProj[q] m*(p+1)) by rw [←mul_assoc,K]] at G
  have U:=Nat.le_of_mul_le_mul_left G B
  have X:=(Nat.coprime_primes Q P).mpr (Linear.smaller Q L).ne
  have E:=plane_bound P A (Nat.pow_pos Q.pos (n:=b))
    ((X.pow_left _).mul_left (X.pow_left b)) (by have :=Linear.smaller Q L;have :=Q.two_le;omega)
  exact (Linear.sharp Q Y P L b).mp (le_antisymm E U)

theorem peak_floor (P:p.Prime) (hm:1<m) (cp:p.Coprime m)
    (M:q∈m.primeFactors) (L:Linear.Range q p)
    (F:Period (m*p) (m*(p+1)) T):
    component m q + (Nat.clog q (p+1)-1)≤T.factorization q:=by
  have Q:=(Nat.mem_primeFactors.mp M).1
  obtain ⟨n,N,C,G⟩:=plane_exists P
    (by have :=Linear.smaller Q L;have :=Q.two_le;omega) (by omega) cp cp
  let s:=ordCompl[q] n
  have S:0<s:=Nat.ordCompl_pos q N.ne'
  have H:s*q^n.factorization q=n:=Nat.div_mul_cancel (Nat.ordProj_dvd n q)
  have U:m*(p+1)≤tau (m*p) (s*p*q^n.factorization q):=by
    rw [mul_right_comm,H,G]
  have V:=F.trim (hm.trans_le (Nat.le_mul_of_pos_right _ P.pos)) Q (Nat.mul_pos S P.pos) U le_rfl
  rw [mul_right_comm s p] at V
  exact projected_height P M L S (Nat.coprime_ordCompl Q N.ne')
    (C.of_dvd_right (Nat.ordCompl_dvd n q)) V

end Torus.Cutoff
