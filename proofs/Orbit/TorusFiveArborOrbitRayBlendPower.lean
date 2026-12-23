import TorusFiveArborOrbitRayBlendCross
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}

variable {u v w s x y z:ℕ}


theorem match_power (Q:q.Prime) (O:2<q) (N:ℕ):
    ∃a b:ℕ,N≤q^b ∧ inside (q*q^b) (2^(a+1)):=by
  obtain ⟨u,v,D,H,G⟩:=power_pair Q O
  let c:=N+1
  let i:=Nat.log 2 (q*q^c)
  have J:N≤q^c:=by
    exact ((Nat.lt_two_pow_self (n:=N)).le.trans (Nat.pow_le_pow_right Nat.prime_two.pos
      (show N≤c by unfold c;omega))).trans (Nat.pow_le_pow_left O.le c)
  have K:0<q*q^c:=Nat.mul_pos Q.pos (Nat.pow_pos Q.pos)
  have E:∃j n:ℕ,0<j ∧ inside ((q*q^c)*(q^u)^n) (2^j*(2^v)^n):=by
    rcases lt_or_gt_of_ne D with I|I
    · have R:2≤ i:=by
        apply Nat.le_log_of_pow_le (by decide)
        have :=Nat.le_self_pow (show c≠0 by unfold c;omega) q
        nlinarith
      have B:2*2^(i-1)≤q*q^c:=by
        rw [←pow_succ',Nat.sub_add_cancel (by omega:1≤ i)]
        exact Nat.pow_log_le_self _ K.ne'
      obtain ⟨n,M⟩:=down_cross I (Nat.pow_pos Q.pos) G
        (Nat.pow_pos Nat.prime_two.pos) B
      exact ⟨i-1,n,by omega,M⟩
    have B:q*q^c≤2^(i+1):=(Nat.lt_pow_succ_log_self (by decide:1<2) _).le
    obtain ⟨n,M⟩:=up_cross I (Nat.pow_pos Nat.prime_two.pos) H K B
    exact ⟨i+1,n,by omega,M⟩
  obtain ⟨j,n,R,W⟩:=E
  refine ⟨j+v*n-1,c+u*n,J.trans (Nat.pow_le_pow_right Q.pos (by omega)),?_⟩
  rw [Nat.sub_add_cancel (by omega:1≤j+v*n),pow_add q c,pow_add 2 j,pow_mul q u,pow_mul 2 v,←mul_assoc]
  exact W


end Torus.Duplex.Ridge.Palette
