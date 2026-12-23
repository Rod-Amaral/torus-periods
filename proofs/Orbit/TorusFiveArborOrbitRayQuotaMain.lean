import TorusFiveArborOrbitRayQuotaGap
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}

variable {b₀ b₁ u₀ v₀ w₀ h₀ t₀ x₀ y₀ z₀ k₀ D A K:ℕ} {S:Finset ℕ}


def Drop (r q k A p:ℕ):Prop :=
  2*(r*q^A)<p ∧ 12*q+4≤p ∧
  ∀a:ℕ,0<a → a≤A →
    q*exactFormula (r*q^a*p)∣hi (r*q^a) p ∧
    (exactFormula (r*q^a*p)).factorization q≤(exactFormula (q^a)).factorization q+k ∧
    (r<q → Nat.clog q (p+1)=k+1 ∧ Nat.clog q (r*(p+1))=k+2 ∧
      (exactFormula (r*q^a*p)).factorization q=(exactFormula (q^a)).factorization q+k)

def LowerIntervals (r q:ℕ):Prop :=
  ∀N:ℕ,∃k:ℕ,N<k ∧ ∀A p:ℕ,p.Prime → q^(k+1)<r*(p+1) →
    buffer r*q^A*(r*(p+1)-q^(k+1))≤q^(k+1) → Drop r q k A p

theorem quota_intervals (M:2≤m) (H:h.Prime) (B:0<b) (Z:m<h)
    (R:r=m*h^b) (J:TailRoom m (h^b)) (Q:q.Prime) (C:r.Coprime q):
    LowerIntervals r q:=by
  have O:2≤r:=by rw [R];exact M.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos H.pos))
  intro N
  obtain ⟨j,G,U⟩:=matching (by omega:0<r) (by positivity:0<4*(4*r*r)) Q.pos
    (N+12*r*q+4*r+1)
  obtain ⟨k,K⟩:=Nat.exists_eq_add_of_le (by omega:1≤j)
  rw [K,add_comm 1] at U
  refine ⟨k,by omega,fun A p P D W=>?_⟩
  let d:=r*(p+1)-q^(k+1)
  have I:0<d:=Nat.sub_pos_of_lt D
  have E:q^(k+1)+d=r*(p+1):=Nat.add_sub_of_le D.le
  obtain ⟨Y,V,L,F⟩:=matched_reserve M H B Z R J Q (by omega) U P I E W
  refine ⟨L,V,fun a A₀ A₁=>?_⟩
  have X:=quota_upper O Q C P L V Y E F A₀ A₁
  have T:2*(r*q^a)<p:=(Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left r
    (Nat.pow_le_pow_right Q.pos A₁))).trans_lt L
  refine ⟨(quota_gap O Q C A₀ P T V (by omega) X D).1,X,fun Z₀=>?_⟩
  have :=Nat.mul_le_mul_right (p+1) O
  obtain ⟨R₀,R₁⟩:=rounded_pair O Q Z₀ D (by omega)
  have S:=(quota_saves O Q Z₀ P L V Y E I F).2.2.2.2 a A₀ A₁
  rw [R₀,Nat.add_sub_cancel] at S
  exact ⟨R₀,R₁,S⟩

end Torus.High
