import TorusFiveArborOrbitRayQuotaMix
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}

variable {b₀ b₁ u₀ v₀ w₀ h₀ t₀ x₀ y₀ z₀ k₀ D A K:ℕ} {S:Finset ℕ}


def Paired (r d x p:ℕ):Prop :=
  ∀l∈r.primeFactors,∃j:ℕ,close (4*r*r) (r*(p+1-d)) (l^j) ∧ close (4*r*r) (r*x) (l^j)

theorem tail_reserve (M:2≤m) (H:h.Prime) (B:0<b) (Z:m<h)
    (R:r=m*h^b) (P:p.Prime)
    (J:TailRoom m (h^b))
    (G:129*(d+8*r)+257≤p)
    (L:Paired r d x p) (X:2≤x):
    Reserve r p d x:=by
  have V:=Nat.pow_pos H.pos (n:=b)
  have D:m≤r:=by rw [R];exact Nat.le_mul_of_pos_right _ V
  have U:h^b≤r:=by rw [R];exact Nat.le_mul_of_pos_left _ (by omega)
  have E:h∈r.primeFactors:=Nat.mem_primeFactors.mpr ⟨H,by
    rw [R];exact dvd_mul_of_dvd_right (dvd_pow_self _ B.ne') _,by omega⟩
  obtain ⟨i,S,A⟩:=L h E
  have I:=Nat.div_le_self d m
  have K:r<h*h^b:=by rw [R];exact Nat.mul_lt_mul_of_pos_right Z V
  have T:=coverage H (by omega) K (by omega)
    (S.weaken (Nat.le_mul_of_pos_right _ (by omega:0<r))) (Nat.sub_le_sub_left I (p+1))
  obtain ⟨u,w,Y,C,O,F,W⟩:=reassign M V R X A T
  have Q:=leading_reserve M V R P J G O W L
  have N:=prime_reserve H B P (by omega:129*(d/m+8*h^b)+257≤p) F C
  have C₀:Nat.Coprime m h:=(Nat.coprime_of_lt_prime (by omega) Z H).symm
  rw [←Y,R]
  exact Reserve.join (by omega) V P.pos (C₀.pow_right _) Q N

end Torus.High
