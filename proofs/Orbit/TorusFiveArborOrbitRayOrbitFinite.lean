import TorusFiveArborOrbitRayOrbitRare
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}

variable {b₀ b₁ u₀ v₀ w₀ h₀ t₀ x₀ y₀ z₀ k₀ D A K:ℕ} {S:Finset ℕ}


theorem finite_blocked (R:2≤r):Set.Finite {q:ℕ|Blocked r q}:=by
  by_contra G
  obtain ⟨S,F,B⟩:=Set.Infinite.exists_subset_card_eq G ((guard r).divisors.card+1)
  have :=rare (S:=S) R (fun q U=>F U)
  omega

theorem cofinite (R:2≤r):
    ∃S:Finset ℕ,S.card≤(guard r).divisors.card ∧
      ∀q:ℕ,q.Prime → r<q → q∉S → Recurrent r q:=by
  classical
  let S:Finset ℕ:=(finite_blocked R).toFinset
  have E (q:ℕ):q∈S ↔ Blocked r q:=by simp [S]
  refine ⟨S,rare R (fun q H=>(E q).mp H),fun q Q D U=>?_⟩
  by_contra K
  exact U ((E q).mpr ⟨Q,D,K⟩)

theorem simultaneous_powers (R:2≤r):
    ∃S:Finset ℕ,S.card≤(guard r).divisors.card ∧
      ∀q:ℕ,q.Prime → r<q → q∉S → ∀A N:ℕ,∃p:ℕ,p.Prime ∧ N<p ∧ 2*(r*q^A)<p ∧
        12*q+4≤p ∧ Nat.clog q (r*(p+1))=Nat.clog q (p+1)+1 ∧
        ∀a:ℕ,0<a → a≤A →
          (exactFormula (r*q^a*p)).factorization q=
            (exactFormula (q^a)).factorization q+(Nat.clog q (p+1)-1) ∧
          q*exactFormula (r*q^a*p)∣hi (r*q^a) p:=by
  obtain ⟨S,V,G⟩:=cofinite R
  refine ⟨S,V,fun q Q D U A N=>?_⟩
  obtain ⟨p,B,P,L,H,W,F⟩:=G q Q D U A N
  refine ⟨p,P,B,L,H,W,fun a Y M=>⟨F a Y M,?_⟩⟩
  have K:=(Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left r (Nat.pow_le_pow_right Q.pos M))).trans_lt L
  exact (product_gap R Q D Y P K H (F a Y M) W).1
end Torus.High
