import TorusFiveDigitClass
namespace Torus.Interleave
open Digits
variable {a p k t j x y z r s n : ℕ}

def weave (a t x r:ℕ) : ℤ := encode 2 a x + 2*encode 2 t r

theorem unit (x:ℕ) : digit 2 (x%2)=3*(↑(x%2):ℤ) := by
  rcases (show x%2=0 ∨ x%2=1 by omega) with e|e <;> rw [e] <;> decide

theorem start (a t x r:ℕ) :
    weave (a+1) t x r ≡ 3*(↑(x%2):ℤ) [ZMOD 2] := by
  unfold weave
  apply low.trans
  rw [encode,unit]
  exact low_dvd (by decide)

theorem read (h:(2:ℤ) ∣ weave (a+1) t y s-weave (a+1) t x r) :
    x%2=y%2 := by
  have v := (start a t x r).symm.trans ((Int.modEq_iff_dvd.mpr h).trans (start a t y s))
  rcases (show x%2=0 ∨ x%2=1 by omega) with e|e <;>
    rcases (show y%2=0 ∨ y%2=1 by omega) with g|g <;> rw [e,g] at v ⊢ <;> revert v <;> decide

theorem flip (h:x%2=y%2) :
    weave (a+1) t y s - weave (a+1) t x r =
      2*(weave t a s (y/2)-weave t a r (x/2)) := by
  unfold weave
  simp only [encode,h]
  norm_num [stride]
  ring

theorem next (h:(2:ℤ)^(k+1) ∣ weave (a+1) t y s-weave (a+1) t x r) :
    x%2=y%2 ∧ (2:ℤ)^k ∣ weave t a s (y/2)-weave t a r (x/2) := by
  have e := read ((dvd_pow_self _ (Nat.succ_ne_zero k)).trans h)
  rw [pow_succ',flip e,Int.mul_dvd_mul_iff_left (by decide : (2:ℤ)≠0)] at h
  exact ⟨e,h⟩

theorem merge (lo:x%2=y%2) (hi:(2:ℤ)^k ∣ (↑(y/2):ℤ)-↑(x/2)) :
    (2:ℤ)^(k+1) ∣ (y:ℤ)-x := by
  rw [pow_succ',diff_digit (p:=2) lo.symm]
  exact mul_dvd_mul_left _ hi

theorem read_both (l:k≤a) (m:k≤t)
    (h:(2:ℤ)^(2*k) ∣ weave a t y s-weave a t x r) :
    (2:ℤ)^k ∣ (y:ℤ)-x ∧ (2:ℤ)^k ∣ (s:ℤ)-r := by
  induction k generalizing a t x y r s with
  | zero => simp
  | succ k ih =>
    cases a with
    | zero => omega
    | succ a =>
      cases t with
      | zero => omega
      | succ t =>
        rw [show 2*(k+1)=2*k+1+1 by omega] at h
        obtain ⟨u,w⟩ := next h
        obtain ⟨v,z⟩ := next w
        obtain ⟨d,e⟩ := ih (by omega : k≤a) (by omega : k≤t) z
        exact ⟨merge u d,merge v e⟩

#print axioms read_both
end Torus.Interleave
