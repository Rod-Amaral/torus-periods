import TorusFiveArborOrbitRayFoldTop
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}

variable {b₀ b₁ u₀ v₀ w₀ h₀ t₀ x₀ y₀ z₀ k₀ D A K:ℕ} {S:Finset ℕ}


theorem full_savings (M:2≤m) (V:Squarefree m) (H:h.Prime) (Z:m<h)
    (J:TailRoom m h) (N:ℕ):
    ∃S:Finset ℕ,S.card=N ∧ ∀p∈S,p.Prime ∧ N<p ∧ 12*(m*h)+4≤p ∧
      Squarefree (m*h*p) ∧ (m*h*p).primeFactors.card=m.primeFactors.card+2 ∧
      (m*h)*exactFormula (m*h*p)∣hi (m*h) p ∧
      Nat.clog h (m*(p+1))=Nat.clog h (p+1)+1 ∧
      (exactFormula (m*h*p)).factorization h=Nat.clog h (p+1)+1:=by
  obtain ⟨K,E⟩:=append_prime M V H Z
  obtain ⟨S,G,U⟩:=tail_joint M H Nat.one_pos Z (by rwa [pow_one]) N
  simp only [pow_one,AllDrop,Nat.prod_primeFactors_of_squarefree K,
    formula_odd_prime h H (by omega),Nat.factorization_pow_self H] at U
  refine ⟨S,G,fun p D=>?_⟩
  obtain ⟨P,L,W,A,T,B⟩:=U p D
  obtain ⟨Y,I⟩:=append_prime (M.trans (Nat.le_mul_of_pos_right _ H.pos)) K P (by omega)
  have :=Nat.clog_pos H.one_lt (by omega:1<p+1)
  exact ⟨P,L,W,Y,by omega,A,T,by omega⟩

theorem pair_savings (L:l.Prime) (H:h.Prime) (Z:l<h) (N:ℕ):
    ∃S:Finset ℕ,S.card=N ∧ ∀p∈S,p.Prime ∧ N<p ∧ 12*(l*h)+4≤p ∧
      Squarefree (l*h*p) ∧ (l*h*p).primeFactors.card=3 ∧
      (l*h)*exactFormula (l*h*p)∣hi (l*h) p ∧
      Nat.clog h (l*(p+1))=Nat.clog h (p+1)+1 ∧
      (exactFormula (l*h*p)).factorization h=Nat.clog h (p+1)+1:=by
  have K:=prime_tail L Nat.one_pos H Nat.one_pos (by rwa [pow_one])
  rw [pow_one,pow_one] at K
  simpa only [L.primeFactors,card_singleton] using full_savings L.two_le
    (Nat.squarefree_and_prime_pow_iff_prime.mpr L).1 H Z K N

theorem many_joint (k K:ℕ):
    ∃m h:ℕ,2≤m ∧ K<m*h ∧ h.Prime ∧ m<h ∧
      ∀N:ℕ,∃S:Finset ℕ,S.card=N ∧ ∀p∈S,p.Prime ∧ N<p ∧ 12*(m*h)+4≤p ∧
        Squarefree (m*h*p) ∧ (m*h*p).primeFactors.card=k+3 ∧
        (m*h)*exactFormula (m*h*p)∣hi (m*h) p ∧
        Nat.clog h (m*(p+1))=Nat.clog h (p+1)+1 ∧
        (exactFormula (m*h*p)).factorization h=Nat.clog h (p+1)+1:=by
  obtain ⟨m,M,O,V,D⟩:=many_bases k
  obtain ⟨h,H,Z,Y,J⟩:=next_room M O K
  refine ⟨m,h,M,Y.trans_le (Nat.le_mul_of_pos_left _ (by omega)),H,Z,fun N=>?_⟩
  simpa only [D] using full_savings M V H Z J N

end Torus.High
