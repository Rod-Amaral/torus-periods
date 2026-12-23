import TorusFiveArborOrbitRayQuotaMain
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}

variable {b₀ b₁ u₀ v₀ w₀ h₀ t₀ x₀ y₀ z₀ k₀ D A K:ℕ} {S:Finset ℕ}


theorem prime_tail (L:l.Prime) (A:0<a) (H:h.Prime) (B:0<b) (Z:l^a<h):
    TailRoom (l^a) (h^b):=by
  intro i D
  rw [Nat.primeFactors_prime_pow A.ne' L,mem_singleton] at D
  subst i
  have K:prior (l^a) l=1:=by
    simp [prior,Nat.primeFactors_prime_pow A.ne' L,width]
  let r:=l^a*h^b
  have W:l<h:=(Nat.le_self_pow A.ne' l).trans_lt Z
  have V:0<r:=Nat.mul_pos (Nat.pow_pos L.pos) (Nat.pow_pos H.pos)
  refine ⟨Nat.log l r,?_,?_⟩
  · rw [←pow_succ']
    exact Nat.lt_pow_succ_log_self L.one_lt _
  rw [K,one_mul]
  apply lt_of_le_of_ne (Nat.pow_log_le_self _ V.ne')
  intro E
  have T:h∣l^(Nat.log l r):=by
    rw [E]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ B.ne') _
  exact H.coprime_iff_not_dvd.mp (((Nat.coprime_primes H L).mpr W.ne').pow_right _) T

theorem quota_pair (L:l.Prime) (A:0<a) (H:h.Prime) (B:0<b) (Z:l^a<h)
    (Q:q.Prime) (C:(l^a*h^b).Coprime q):LowerIntervals (l^a*h^b) q:=
  quota_intervals (L.two_le.trans (Nat.le_self_pow A.ne' _)) H B Z rfl
    (prime_tail L A H B Z) Q C

theorem quota_two_primes (L:l.Prime) (H:h.Prime) (Z:l<h)
    (Q:q.Prime) (C:(l*h).Coprime q):LowerIntervals (l*h) q:=by
  simpa only [pow_one] using quota_pair L Nat.one_pos H Nat.one_pos
    (by simpa only [pow_one] using Z) Q (by simpa only [pow_one] using C)

theorem LowerIntervals.many (R:2≤r) (Q:q.Prime) (U:LowerIntervals r q) (A N:ℕ):
    ∃k:ℕ,N<k ∧ ∃S:Finset ℕ,S.card=N ∧ ∀p∈S,p.Prime ∧ N<p ∧
      q^(k+1)<r*(p+1) ∧ buffer r*q^A*(r*(p+1)-q^(k+1))≤q^(k+1) ∧ Drop r q k A p:=by
  have B:0<buffer r:=by unfold buffer;positivity
  obtain ⟨L,F⟩:=many_short_primes N (128*r*r*(buffer r*q^A)) (by have :=Q.pos;positivity)
  obtain ⟨k,K,G⟩:=U ((L+N)*r+N)
  have V:L+N≤q^(k+1)/r:=by
    apply (Nat.le_div_iff_mul_le (by omega:0<r)).mpr
    have :=Nat.lt_pow_self (n:=k+1) Q.one_lt
    omega
  obtain ⟨S,E,T⟩:=F (q^(k+1)/r) (by omega)
  refine ⟨k,by omega,S,E,fun p D=>?_⟩
  obtain ⟨P,Y,I⟩:=T p D
  obtain ⟨J,W⟩:=precision_prime R Y I
  have X:buffer r*q^A*(r*(p+1)-q^(k+1))≤q^(k+1):=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega:0<r))).trans
      ((Nat.le_mul_of_pos_left _ (by omega:0<64*r)).trans W)
  exact ⟨P,by omega,J,X,G A p P J X⟩

end Torus.High
