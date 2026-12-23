import TorusFiveStretchWidth
import TorusFiveArborOrbitRayBandTests
namespace Torus.Cutoff
open Finset
variable {a b d m n k p q t j r l h:ℕ}

open Digits Ovals Extension
variable {S T s u v e w:ℕ}


/-- The middle layer attains its projection bound for every width coprime to p. -/
theorem plane_exists (P:p.Prime) (odd:2<p) (hm:0<m) (cp:p.Coprime m)
    (co:w.Coprime m):
    ∃n:ℕ,0<n ∧ w.Coprime n ∧ tau (m*p) (n*p)=m*(p+1):=by
  induction m using Nat.strong_induction_on generalizing w with
  | ind m ih=>
    by_cases V:m=1
    · subst m
      exact ⟨1,by decide,Nat.coprime_one_right _,by rw [one_mul,one_mul,plane _ P odd]⟩
    obtain ⟨q,Q,D⟩:=Nat.exists_prime_and_dvd V
    let r:=ordCompl[q] m
    let a:=m.factorization q
    have B:0<r:=Nat.ordCompl_pos _ hm.ne'
    have Y:0<a:=Q.factorization_pos_of_dvd hm.ne' D
    have E:r*q^a=m:=Nat.div_mul_cancel (Nat.ordProj_dvd m q)
    have H:r<m:=by
      have :=Nat.mul_lt_mul_of_pos_left (Nat.one_lt_pow Y.ne' Q.one_lt) B
      rwa [mul_one,E] at this
    have R:r∣m:=Nat.ordCompl_dvd m q
    have C:q.Coprime r:=Nat.coprime_ordCompl Q hm.ne'
    have W:=co.of_dvd_right D
    have G:=cp.of_dvd_right D
    obtain ⟨s,S,J,K⟩:=ih r H B (cp.of_dvd_right R) ((co.of_dvd_right R).mul_left C)
    have U:=(J.of_dvd_left (dvd_mul_left q w)).symm
    have X:Nat.Coprime (r*p*(s*p)) q:=(C.symm.mul_left G).mul_left (U.mul_left G)
    have Z:=amplifies_ceiling Q (Nat.mul_pos B P.pos) Y (C.symm.mul_left G)
    let e:=Nat.clog q (2*(r*p))+cost q a
    refine ⟨s*q^e,Nat.mul_pos S (Nat.pow_pos Q.pos),
      (J.of_dvd_left (dvd_mul_right w q)).mul_right (W.pow_right e),?_⟩
    have A:1<r*p*q^a:=by
      rw [mul_right_comm,E]
      exact P.one_lt.trans_le (Nat.le_mul_of_pos_left _ hm)
    have L:=Z.up Q (Nat.mul_pos B P.pos) (Nat.mul_pos S P.pos) X A le_rfl
    change tau (r*p*q^a) (s*p*q^e)=_ at L
    rw [mul_right_comm r p,mul_right_comm s p,E,K,←mul_assoc,mul_comm (q^a) r,E] at L
    exact L

end Torus.Cutoff
