import TorusFiveArborOrbitRayOrbitStreams
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}

variable {b₀ b₁ u₀ v₀ w₀ h₀ t₀ x₀ y₀ z₀ k₀ D A K:ℕ} {S:Finset ℕ}


theorem finite_vulnerable (R:2≤r):Set.Finite {q:ℕ|Vulnerable r q}:=by
  by_contra G
  obtain ⟨S,F,B⟩:=Set.Infinite.exists_subset_card_eq G ((guard r).divisors.card+1)
  have :=few_vulnerable (S:=S) R (fun q U=>F U)
  omega

theorem protected_cofinite (R:2≤r):
    ∃S:Finset ℕ,S.card≤(guard r).divisors.card ∧
      ∀q:ℕ,q.Prime → r<q → q∉S → Protected r q:=by
  classical
  let S:Finset ℕ:=(finite_vulnerable R).toFinset
  have E (q:ℕ):q∈S ↔ Vulnerable r q:=by simp [S]
  refine ⟨S,few_vulnerable R (fun q H=>(E q).mp H),fun q Q D U=>?_⟩
  by_contra K
  exact U ((E q).mpr ⟨Q,D,K⟩)


theorem intervals (R:2≤r):
    ∃S:Finset ℕ,S.card≤(guard r).divisors.card ∧
      ∀q:ℕ,q.Prime → r<q → q∉S →
      ∃B:ℕ,0<B ∧ ∀N:ℕ,∃k:ℕ,N<k ∧
      ∀A p:ℕ,p.Prime → q^(k+1)<r*(p+1) →
        B*q^A*(r*(p+1)-q^(k+1))≤q^(k+1) →
        2*(r*q^A)<p ∧ Nat.clog q (p+1)=k+1 ∧ Nat.clog q (r*(p+1))=k+2 ∧
        ∀a:ℕ,0<a → a≤A →
          (exactFormula (r*q^a*p)).factorization q=(exactFormula (q^a)).factorization q+k ∧
          q*exactFormula (r*q^a*p)∣hi (r*q^a) p:=by
  obtain ⟨S,G,F⟩:=protected_cofinite R
  refine ⟨S,G,fun q Q D U=>?_⟩
  obtain ⟨B,V,W⟩:=F q Q D U
  refine ⟨B,V,fun N=>?_⟩
  obtain ⟨k,K,H⟩:=W N
  refine ⟨k,K,fun A p P X L=>?_⟩
  obtain ⟨_,T,M,J,Y⟩:=H A p P X L
  have E:=Nat.le_mul_of_pos_left (r*(p+1)-q^(k+1)) (Nat.mul_pos V (Nat.pow_pos Q.pos (n:=A)))
  have :=Nat.mul_le_mul_right (p+1) R
  obtain ⟨I,O⟩:=rounded_pair R Q D X (by omega)
  refine ⟨T,I,O,fun a Z U=>?_⟩
  have B:=(Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left r (Nat.pow_le_pow_right Q.pos U))).trans_lt T
  have C:=Y a Z U
  refine ⟨?_,(product_gap R Q D Z P B M C J).1⟩
  rwa [I,Nat.add_sub_cancel] at C
end Torus.High
