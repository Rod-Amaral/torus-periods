import TorusFiveArborOrbitRayBandList
namespace Torus.Cutoff
open Finset
variable {a b d m n k p q t j r l h:ℕ}


open Digits

theorem max_iff (hm:1<m) (P:p.Prime) (large:2*m<p) (hn:0<n):
    tau (m*p) n=2*(m*p) ↔ p^2∣n ∧ tau m (n/p^2)=2*m:=by
  constructor
  · intro H
    have D:p^2∣n:=by
      by_contra G
      have :=below_square hm P large hn G
      have K:=Nat.mul_lt_mul_of_pos_left (show p+1<2*p by omega) (by omega:0<m)
      rw [H,show 2*(m*p)=m*(2*p) by ring] at this
      omega
    refine ⟨D,?_⟩
    obtain ⟨k,rfl⟩:=D
    rw [above_square hm P large (Nat.pos_of_mul_pos_left hn),
      show 2*(m*p)=p*(2*m) by ring] at H
    rw [Nat.mul_div_cancel_left _ (Nat.pow_pos P.pos)]
    exact (Nat.mul_right_inj P.ne_zero).mp H
  rintro ⟨D,H⟩
  obtain ⟨k,rfl⟩:=D
  rw [Nat.mul_div_cancel_left _ (Nat.pow_pos P.pos)] at H
  rw [above_square hm P large (Nat.pos_of_mul_pos_left hn),H]
  ring

theorem max_lift (hm:1<m) (P:p.Prime) (large:2*m<p)
    (R:∀n,0<n → (tau m n=2*m ↔ k∣n)) (hn:0<n):
    tau (m*p) n=2*(m*p) ↔ p^2*k∣n:=by
  rw [max_iff hm P large hn]
  constructor
  · rintro ⟨V,Z⟩
    have D:=(R _ (Nat.div_pos (Nat.le_of_dvd hn V) (Nat.pow_pos P.pos))).mp Z
    have :=Nat.mul_dvd_mul_left (p^2) D
    rwa [Nat.mul_div_cancel' V] at this
  rintro ⟨j,rfl⟩
  rw [mul_assoc] at hn ⊢
  rw [Nat.mul_div_cancel_left _ (Nat.pow_pos P.pos)]
  exact ⟨dvd_mul_right ..,(R _ (Nat.pos_of_mul_pos_left hn)).mpr (dvd_mul_right ..)⟩

theorem max_binary (hn:0<n):tau 2 n=2*2 ↔ 2∣n:=by
  have K:=power_full_iff (b:=1) Nat.prime_two Nat.one_pos
  rw [formula_binary 1 Nat.one_pos,Nat.factorization_pow_self Nat.prime_two] at K
  have X:tau 2 2=2*2:=K.mpr le_rfl
  by_cases D:2∣n
  · exact iff_of_true (le_antisymm (tau_bound _ _) (X.ge.trans
      (mono_height (by decide) (by decide) D))) D
  have H:=(formula_period 2 (by decide)).1.1.reduce (by decide) hn
  rw [show exactFormula 2=2 from formula_binary 1 Nat.one_pos,
    (Nat.prime_two.coprime_iff_not_dvd.mpr D).symm.gcd_eq_one,one_column (by decide)] at H
  exact iff_of_false (by omega) D

theorem max_three (Q:q.Prime) (big:4<q) (P:p.Prime) (large:4*q<p) (hn:0<n):
    tau (2*q*p) n=2*(2*q*p) ↔ 2*q^2*p^2∣n:=by
  have F (k:ℕ) (H:0<k):tau (2*q) k=2*(2*q) ↔ q^2*2∣k:=
    max_lift (by decide) Q big (fun _=>max_binary) H
  rw [max_lift (by omega) P (by omega) F hn,show p^2*(q^2*2)=2*q^2*p^2 by ring]

end Torus.Cutoff
