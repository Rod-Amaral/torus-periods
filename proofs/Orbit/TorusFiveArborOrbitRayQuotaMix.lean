import TorusFiveArborOrbitRayQuota
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}

variable {b₀ b₁ u₀ v₀ w₀ h₀ t₀ x₀ y₀ z₀ k₀ D A K:ℕ} {S:Finset ℕ}


theorem reassign (M:2≤m) (V:0<v) (R:r=m*v) (X:2≤x)
    (H:close (4*r*r) (r*x) h)
    (G:h≤v*z):∃u w:ℕ,u+w=x ∧ u*m+w≤z ∧ 4*r*(u+w*v)≤(4*r+1)*x ∧
      2≤u*m+w ∧ 2≤u+w*v:=by
  let w:=m*x-z
  have K:0<r:=by rw [R];positivity
  have S:4*r*(v*w)≤x:=by
    apply Nat.le_of_mul_le_mul_left _ K
    have B:v*w=r*x-v*z:=by unfold w;rw [Nat.mul_sub,R];congr 1;ring
    rw [B,mul_left_comm r (4*r),←mul_assoc (4*r) r,Nat.mul_sub]
    have C:=H.1
    rw [add_mul,one_mul] at C
    rcases le_total h (r*x) with F|F
    · have :=Nat.mul_le_mul_left (4*r*r) G
      omega
    have :=Nat.mul_le_mul_left (4*r*r) (F.trans G)
    omega
  have D:w≤x:= (Nat.le_mul_of_pos_left w V).trans
    ((Nat.le_mul_of_pos_left _ (by omega:0<4*r)).trans S)
  have U:=Nat.mul_le_mul_left w M
  have J:=Nat.le_mul_of_pos_left w V
  have O:=Nat.le_mul_of_pos_right (x-w) (show 0<m by omega)
  refine ⟨x-w,w,by omega,?_,?_,by omega,?_⟩
  · rw [Nat.sub_mul,mul_comm x m]
    have T:=Nat.mul_le_mul_right m D
    rw [mul_comm x m] at T
    unfold w at *
    omega
  · rw [mul_add,add_mul,one_mul,mul_comm w v]
    have :=Nat.mul_le_mul_left (4*r) (Nat.sub_le x w)
    omega
  rw [mul_comm w v]
  omega

def TailRoom (m v:ℕ):Prop :=
  ∀l∈m.primeFactors,∃k:ℕ,m*v<l*l^k ∧ prior m l*l^k<m*v

theorem leading_reserve (M:2≤m) (V:0<v) (R:r=m*v) (P:p.Prime)
    (J:TailRoom m v)
    (G:129*(d+8*r)+257≤p)
    (W:4*r*y≤(4*r+1)*x) (Y:2≤y)
    (L:∀l∈r.primeFactors,∃j:ℕ,close (4*r*r) (r*(p+1-d)) (l^j) ∧ close (4*r*r) (r*x) (l^j)):
    Reserve m p (d/v) y:=by
  have B:m≤r:=by rw [R];exact Nat.le_mul_of_pos_right _ V
  have D:0<r:=by omega
  apply reserve_of_fits P (by omega) Y
  intro l H
  obtain ⟨Q,U,_⟩:=Nat.mem_primeFactors.mp H
  have E:l∈r.primeFactors:=Nat.mem_primeFactors.mpr ⟨Q,U.trans (by rw [R];exact dvd_mul_right ..),D.ne'⟩
  obtain ⟨k,K,T⟩:=J _ H
  rw [←R] at K T
  obtain ⟨i,S,A⟩:=L l E
  have X:=Nat.le_of_dvd (by omega:0<m) (Nat.ordProj_dvd m l)
  have Z:4*r≤4*r*r:=Nat.le_mul_of_pos_right _ D
  have I:=(Nat.div_le_self (d/v) (ordCompl[l] m)).trans (Nat.div_le_self _ _)
  refine ⟨by omega,?_⟩
  exact slack (by omega) (Nat.pow_pos Q.pos) (A.weaken Z) W
    (coverage Q (by omega) K (by omega) (S.weaken Z) (Nat.sub_le_sub_left I _)) T

end Torus.High
