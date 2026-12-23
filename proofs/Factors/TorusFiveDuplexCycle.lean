import TorusFiveDuplexHeight
namespace Torus.Duplex
open Ovals Extension
variable {p a b j : ℕ}

variable {D T n m :ℕ} {C:Prop}

def pattern (D:ℕ) (C:Prop) (n:ℕ) := D∣n ∧ (C ∨ D*2∣n ∨ D*3∣n)

theorem congruent (h:n ≡ m [MOD D*6]) : pattern D C n ↔ pattern D C m := by
  have x := h.of_dvd (dvd_mul_right D 6)
  have y := h.of_dvd (Nat.mul_dvd_mul_left D (by decide : 2∣6))
  have z := h.of_dvd (Nat.mul_dvd_mul_left D (by decide : 3∣6))
  unfold pattern
  rw [x.dvd_iff dvd_rfl,y.dvd_iff dvd_rfl,z.dvd_iff dvd_rfl]

theorem cycle (hD:0<D) :
    (∀ n, pattern D C (n+T) ↔ pattern D C n) ↔ D∣T ∧ (C ∨ D*6∣T) := by
  constructor
  · intro step
    have H : pattern D C (D*2) := ⟨dvd_mul_right _ _,Or.inr (Or.inl dvd_rfl)⟩
    have u := (Nat.dvd_add_iff_right H.1).mpr ((step _).mpr H).1
    refine ⟨u,or_iff_not_imp_left.mpr ?_⟩
    intro no
    obtain ⟨v,rfl⟩ := u
    have rule (r:ℕ) : pattern D C (D*r) ↔ (2∣r ∨ 3∣r) := by
      simp only [pattern,no,false_or,dvd_mul_right,true_and,Nat.mul_dvd_mul_iff_left hD]
    have a := step (D*1)
    have b := step (D*3)
    rw [←Nat.mul_add,rule,rule] at a b
    rw [Nat.mul_dvd_mul_iff_left hD]
    apply (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd <;> omega
  · rintro ⟨hd,h|h⟩ n
    · simp only [pattern,h,true_or,and_true];exact (Nat.dvd_add_iff_left hd).symm
    exact congruent ((Nat.modEq_iff_dvd' (Nat.le_add_right n T)).mpr (by simpa using h)).symm

def PeakPeriod (p T:ℕ) := ∀ k:ℕ, tau (6*p) (p+p^2*(k+T))=6*(p+1) ↔
    tau (6*p) (p+p^2*k)=6*(p+1)

theorem sample (hp:p.Prime) (big:41≤p) (k:ℕ) :
    tau (6*p) (p+p^2*k)=6*(p+1) ↔ pattern (baseHeight p) (Corner p) (1+p*k) := by
  have c : p.Coprime (1+p*k) := by
    have e : 1 ≡ 1+p*k [MOD p] := (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr (by simp)
    rw [Nat.Coprime,Nat.gcd_comm,←e.gcd_eq,Nat.gcd_one_left]
  rw [show p+p^2*k=(1+p*k)*p by ring]
  exact heights hp big (by omega) c

theorem cod (hp:p.Prime) (big:41≤p) : p.Coprime (baseHeight p*6) := by
  rw [mul_comm]
  exact ((cop hp big (lo p) (mid p+1)).of_dvd_right (dvd_mul_right p p)).symm

#print axioms cycle
#print axioms sample
end Torus.Duplex
