import TorusFiveArborOrbitRayFoldExist
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}

variable {b₀ b₁ u₀ v₀ w₀ h₀ t₀ x₀ y₀ z₀ k₀ D A K:ℕ} {S:Finset ℕ}


theorem Reserve.top (P:p.Prime) (M:2≤m) (H:h.Prime) (B:0<b) (Z:m<h)
    (F:Reserve (m*h^b) p d (p+1+d))
    (W:12*(m*h^b)+4≤p) (Y:d<p+1) (A:Around (m*h^b) p d):
    Nat.clog h (m*(p+1))=Nat.clog h (p+1)+1 ∧
    (exactFormula (m*h^b*p)).factorization h=
      (exactFormula (h^b)).factorization h+(Nat.clog h (p+1)-1):=by
  have E:=Nat.pow_pos H.pos (n:=b)
  have V:=Nat.le_self_pow B.ne' h
  have R:=Nat.le_mul_of_pos_left (h^b) (show 0<m by omega)
  have X:=Nat.le_mul_of_pos_right m E
  obtain ⟨j,J,K⟩:=A h (Nat.mem_primeFactors.mpr ⟨H,dvd_mul_of_dvd_right
    (dvd_pow_self _ B.ne') _,by omega⟩)
  have T:b+1≤j:=by
    by_contra! L
    have :=Nat.pow_le_pow_right H.pos (by omega:j≤b)
    have :=Nat.mul_le_mul_right (p+1) (M.trans X)
    omega
  obtain ⟨k,D⟩:=Nat.exists_eq_add_of_le T
  rw [D,add_assoc,add_comm 1] at J K
  have C:=(Nat.coprime_of_lt_prime (by omega) Z H).symm
  have U:=F.applies H B P M C (by omega) Y K
  rw [pow_add,mul_comm m (h^b),mul_assoc] at J K
  have O:h^(k+1)<m*(p+1):=Nat.lt_of_mul_lt_mul_left J
  have G:p+1≤h^(k+1):=by
    have L:=Nat.mul_le_mul_left (h^b) (Nat.mul_le_mul_right (p+1) M)
    have S:=Nat.le_mul_of_pos_left (p+1) E
    rw [mul_left_comm _ 2] at L
    apply Nat.le_of_mul_le_mul_left _ E
    omega
  obtain ⟨I,Q⟩:=rounded_pair M H Z O G
  refine ⟨by omega,le_antisymm ?_ ?_⟩
  · rw [I,Nat.add_sub_cancel]
    exact U
  exact Extension.lower H B P (by omega)
    (C.mul_left ((Nat.coprime_primes P H).mpr (by omega)))
    (Nat.coprime_of_lt_prime (by omega) (by omega) P).symm (Or.inr (by omega)) (by omega)

theorem tail_joint (M:2≤m) (H:h.Prime) (B:0<b) (Z:m<h)
    (J:TailRoom m (h^b)) (N:ℕ):
    ∃S:Finset ℕ,S.card=N ∧ ∀p∈S,p.Prime ∧ N<p ∧ 12*(m*h^b)+4≤p ∧
      AllDrop (m*h^b) p ∧ Nat.clog h (m*(p+1))=Nat.clog h (p+1)+1 ∧
      (exactFormula (m*h^b*p)).factorization h=
      (exactFormula (h^b)).factorization h+(Nat.clog h (p+1)-1):=by
  have R:2≤m*h^b:=M.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos H.pos))
  obtain ⟨d,S,Y,U⟩:=around_many R N
  refine ⟨S,Y,fun p G=>?_⟩
  obtain ⟨P,L,W,T,A⟩:=U p G
  have F:=tail_reserve M H B Z rfl P J W (A.paired R T) (by omega)
  exact ⟨P,L,by omega,F.all_drop P (by omega) (by omega) A R
    (fun _=>two_complement M H B Z rfl),F.top P M H B Z (by omega) (by omega) A⟩

end Torus.High
