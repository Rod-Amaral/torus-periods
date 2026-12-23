import TorusFiveArborOrbitRayOrbitEvery
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}

variable {b₀ b₁ u₀ v₀ w₀ h₀ t₀ x₀ y₀ z₀ k₀ D A K:ℕ} {S:Finset ℕ}


def Protected (r q:ℕ):Prop :=
  ∃B:ℕ,0<B ∧ ∀N:ℕ,∃k:ℕ,N<k ∧
    ∀A p:ℕ,p.Prime → q^(k+1)<r*(p+1) →
      B*q^A*(r*(p+1)-q^(k+1))≤q^(k+1) → Saves r q A p

def Vulnerable (r q:ℕ):Prop:=q.Prime ∧ r<q ∧ ¬Protected r q

theorem many_fail (R:2≤r) (Y:2<y) (Q:Vulnerable r q):
    ∃N:ℕ,∀k:ℕ,N<k →
    ∃A p d:ℕ,p.Prime ∧ 0<d ∧ q^(k+1)+d=r*(p+1) ∧
      4096*r+2048≤p ∧ 12*q+4≤p ∧ 2*(r*q^A)<p ∧
      64*r*(r*(q^A*y)*d)≤q^(k+1) ∧ ¬Saves r q A p:=by
  obtain ⟨P,G,X⟩:=Q
  unfold Protected at X
  push Not at X
  let B:=8192*r*r*y
  obtain ⟨N,F⟩:=X B (by unfold B;positivity)
  refine ⟨N+12*r*q+4*r,fun k K=>?_⟩
  obtain ⟨A,p,H,D,E,U⟩:=F k (by omega)
  let d:=r*(p+1)-q^(k+1)
  have J:0<d:=Nat.sub_pos_of_lt D
  have B₁:=Nat.le_mul_of_pos_right (q^A) J
  have V:8192*r*(q^A) < p+1:=by
    apply Nat.lt_of_mul_lt_mul_left (a:=r)
    have T:B*q^A*d<r*(p+1):=E.trans_lt D
    unfold B at T
    have B₄:=Nat.le_mul_of_pos_right (q^A*d) (show 0<y by omega)
    nlinarith only [T,Nat.mul_le_mul_left (8192*r*r) (B₁.trans B₄)]
  have M:12*q+4<p+1:=by
    apply Nat.lt_of_mul_lt_mul_left (a:=r)
    have T:=Nat.lt_pow_self (n:=k+1) P.one_lt
    rw [mul_assoc 12] at K
    rw [mul_add,mul_left_comm r 12,mul_comm r 4]
    omega
  have T:=Nat.le_mul_of_pos_right (8192*r) (Nat.pow_pos P.pos (n:=A))
  refine ⟨A,p,d,H,J,Nat.add_sub_of_le D.le,by omega,by omega,?_,?_,U⟩
  · rw [mul_assoc 8192] at V
    have :=Nat.le_mul_of_pos_right r (Nat.pow_pos P.pos (n:=A))
    omega
  have L:64*r*(r*(q^A*y)*d)≤B*q^A*d:=by
    unfold B
    nlinarith only [Nat.zero_le (r*r*q^A*y*d)]
  exact L.trans E
end Torus.High
