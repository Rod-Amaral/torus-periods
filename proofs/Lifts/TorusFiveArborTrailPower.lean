import TorusFiveArborTrailGraph
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

open Torus.Compression.Pivot.Majority.Rays.Fan


theorem powerBill (p k m:ℕ) [Fact p.Prime] (D:k≤m) :
    p*(p^k-1+bill p m (p^k-1)) = k*(p-1)*p^k := by
  induction k generalizing m with
  | zero =>
    simp only [pow_zero,Nat.sub_self,zero_mul,zero_add]
    have Z (m:ℕ) : bill p m 0 = 0 := by
      induction m with
      | zero=>rfl
      | succ m ih=>simp [bill,ih]
    simp [Z]
  | succ k ih =>
    obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
    have V:=ih m (Nat.le_of_succ_le_succ D)
    have H:=(prime p).pos
    have B:=Nat.pow_pos H (n:=k)
    have C:(p^(k+1)-1)/p=p^k-1:=by
      apply Nat.div_eq_of_lt_le
      · rw [mul_comm _ p,pow_succ',Nat.mul_sub,mul_one]
        omega
      rw [Nat.sub_add_cancel B,pow_succ',mul_comm (p^k)]
      have:=Nat.mul_pos H B
      omega
    rw [bill,C]
    have X:p^(k+1)-1=p*(p^k-1)+(p-1):=by
      rw [pow_succ',Nat.mul_sub,mul_one]
      have K:=Nat.mul_le_mul_left p (show 1≤p^k from B)
      rw [mul_one] at K
      omega
    rw [X,pow_succ']
    calc
      _=p*(p*(p^k-1+bill p m (p^k-1)))+p*((p-1)*p^k):=by
        have K:p^k=p^k-1+1:=by omega
        have R:(p-1)*p^k=(p-1)*(p^k-1)+(p-1):=by
          rw [←Nat.mul_succ, Nat.succ_eq_add_one,←K]
        rw [R]
        ring
      _=_:=by rw [V];ring

theorem powerLimit (H:Feasible p (k+a) n z) (L:S⊆range (p^(k+a))) (Q:Safe p (k+a) d z S)
    (K:Together p d z S) (B:p^k≤S.card) : k*(p-1)≤p^(a+1) := by
  have E:=Nat.pow_pos (prime p).pos (n:=k)
  have V:=toll H L Q K (show p^k-1<S.card by omega)
  have I:=Nat.mul_le_mul_left p ((Nat.add_le_add_right (Nat.sub_le_sub_right B 1) _).trans V)
  rw [powerBill p k _ (by omega),pow_add,mul_comm (p^k) (p^a),←mul_assoc,←pow_succ'] at I
  exact Nat.le_of_mul_le_mul_right I E

end Torus.Chain.Canopy
