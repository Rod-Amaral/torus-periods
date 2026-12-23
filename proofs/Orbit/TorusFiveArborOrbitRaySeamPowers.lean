import TorusFiveArborOrbitRaySeamTilt
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}

variable {u v w s x y z:ℕ}


theorem tilt_powers (Q:q.Prime) (O:2<q) (D:2≤d) (N:ℕ):
    ∃a b:ℕ,N≤q^b ∧ Tilt d (q*q^b) (2^(a+1)):=by
  obtain ⟨u,v,ne,H,G⟩:=tilt_pair Q O D
  let c:=N+1
  let i:=Nat.log 2 (q*q^c)
  have J:N≤q^c:=by
    exact ((Nat.lt_two_pow_self (n:=N)).le.trans (Nat.pow_le_pow_right Nat.prime_two.pos
      (show N≤c by unfold c;omega))).trans (Nat.pow_le_pow_left O.le c)
  have K:0<q*q^c:=Nat.mul_pos Q.pos (Nat.pow_pos Q.pos)
  have E:∃j n:ℕ,0<j ∧ Tilt d ((q*q^c)*(q^u)^n) (2^j*(2^v)^n):=by
    rcases lt_or_gt_of_ne ne with I|I
    · have R:2≤ i:=by
        apply Nat.le_log_of_pow_le (by decide)
        have :=Nat.le_self_pow (show c≠0 by unfold c;omega) q
        nlinarith
      have B:2*2^(i-1)≤q*q^c:=by
        rw [←pow_succ',Nat.sub_add_cancel (by omega:1≤ i)]
        exact Nat.pow_log_le_self _ K.ne'
      obtain ⟨n,M⟩:=tilt_down D I (Nat.pow_pos Q.pos) G
        (Nat.pow_pos Nat.prime_two.pos) B
      exact ⟨i-1,n,by omega,M⟩
    have B:q*q^c≤2^(i+1):=(Nat.lt_pow_succ_log_self (by decide:1<2) _).le
    obtain ⟨n,M⟩:=tilt_up D I (Nat.pow_pos Nat.prime_two.pos) H K B
    exact ⟨i+1,n,by omega,M⟩
  obtain ⟨j,n,R,W⟩:=E
  refine ⟨j+v*n-1,c+u*n,J.trans (Nat.pow_le_pow_right Q.pos (by omega)),?_⟩
  rw [Nat.sub_add_cancel (by omega:1≤j+v*n),pow_add q c,pow_add 2 j,pow_mul q u,pow_mul 2 v,←mul_assoc]
  exact W



structure Window (q d K B:ℕ):Prop where
  big:17≤q
  level:4096*q≤d
  gap:128*q≤q*B-K
  lower:K≤d*(q*B-K)
  upper:d*(q*B-K)≤2*K

theorem tilt_windows (Q:q.Prime) (O:17≤q) (D:4096*q≤d) (N:ℕ):
    ∃a b:ℕ,N≤2^(a+1) ∧ Window q d (2^(a+1)) (q^b):=by
  obtain ⟨a,b,G,L,R⟩:=tilt_powers Q (by omega) (by omega:2≤d) (2*N+2*(d*(128*q)))
  rw [add_mul,one_mul] at L
  rw [add_mul] at R
  have E:2^(a+1)≤d*(q*q^b-2^(a+1)):=by rw [Nat.mul_sub];omega
  have H:d*(q*q^b-2^(a+1))≤2*2^(a+1):=by rw [Nat.mul_sub];omega
  have A:=G.trans (Nat.le_mul_of_pos_left _ Q.pos)
  have C:=Nat.mul_le_mul_right (q*q^b-2^(a+1)) (show 1≤d by omega)
  rw [one_mul] at C
  have B:q*q^b≤2*2^(a+1):=by
    have :=Nat.mul_le_mul_right (q*q^b-2^(a+1)) (show 2≤d by omega)
    omega
  have Y:d*(128*q)≤d*(q*q^b-2^(a+1)):=by omega
  exact ⟨a,b,by omega,O,D,Nat.le_of_mul_le_mul_left Y (by omega),E,H⟩

end Torus.Duplex.Ridge.Palette
