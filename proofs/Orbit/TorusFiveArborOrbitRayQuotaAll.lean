import TorusFiveArborOrbitRayQuotaMore
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}

variable {b₀ b₁ u₀ v₀ w₀ h₀ t₀ x₀ y₀ z₀ k₀ D A K:ℕ} {S:Finset ℕ}


theorem many_quotas (k N:ℕ):
    ∃r:ℕ,N<r ∧ 2≤r ∧ Ordered r ∧ Squarefree r ∧ r.primeFactors.card=k+2 ∧
      ∀q:ℕ,q.Prime → r.Coprime q → LowerIntervals r q:=by
  obtain ⟨m,M,O,S,D⟩:=many_bases k
  obtain ⟨h,H,L,Y,J⟩:=next_room M O N
  obtain ⟨U,V⟩:=append_prime M S H L
  have P:m≤m*h:=Nat.le_mul_of_pos_right _ H.pos
  have :=Nat.le_mul_of_pos_left h (show 0<m by omega)
  refine ⟨m*h,by omega,by omega,O.append M H L,U,by omega,fun q Q C=>?_⟩
  exact quota_intervals M H Nat.one_pos L (by rw [pow_one]) (by rwa [pow_one]) Q C

theorem quota_prime_pair (L:l.Prime) (H:h.Prime) (Z:l<h)
    (Q:q.Prime) (C:l*h<q) (A N:ℕ):
    ∃k:ℕ,N<k ∧ ∃S:Finset ℕ,S.card=N ∧ ∀p∈S,p.Prime ∧ N<p ∧
      ∀a:ℕ,0<a → a≤A →
        (exactFormula (l*h*q^a*p)).factorization q=(exactFormula (q^a)).factorization q+k ∧
        Nat.clog q (p+1)=k+1 ∧ Nat.clog q (l*h*(p+1))=k+2 ∧
        q*exactFormula (l*h*q^a*p)∣hi (l*h*q^a) p:=by
  have O:2≤l*h:=L.two_le.trans (Nat.le_mul_of_pos_right _ H.pos)
  have V:=(Nat.coprime_of_lt_prime (by omega) C Q).symm
  obtain ⟨k,K,S,T,F⟩:=(quota_two_primes L H Z Q V).many O Q A N
  refine ⟨k,K,S,T,fun p G=>?_⟩
  obtain ⟨P,Y,_,_,_,_,J⟩:=F p G
  refine ⟨P,Y,fun a B D=>?_⟩
  obtain ⟨X,_,M⟩:=J a B D
  obtain ⟨W,R,E⟩:=M C
  exact ⟨E,W,R,X⟩

end Torus.High
