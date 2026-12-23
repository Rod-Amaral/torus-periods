import TorusFiveFairLoss
namespace Torus.Duplex.Fair
open Digits Ovals Finset
variable {a b d m n k p q t j r l:ℕ} {u v w:ZMod 3} {x y:ZMod 2}

variable {i j k:ℤ}
theorem baseEq (le:r≤l) (h:i ≡ j [ZMOD (p^l:ℕ)]) : i ≡ j [ZMOD (p^r:ℕ)] :=
  Int.ModEq.of_dvd (by exact_mod_cast pow_dvd_pow p le) h

theorem digitEq (hp:0<p) (le:r<l) (h:i ≡ j [ZMOD (p^l:ℕ)]) :
    dig p (p^r) i = dig p (p^r) j := by
  let m := (p^r:ℕ)
  have f := baseEq le.le h
  have g := baseEq (Nat.succ_le_of_lt le) h
  rw [pow_succ,Nat.cast_mul] at g
  have I := Int.emod_add_mul_ediv i m
  have J := Int.emod_add_mul_ediv j m
  rw [show i%m=j%m from f] at I
  have d : j-i=(m:ℤ)*(j/m-i/m) := by linear_combination I-J
  rw [Int.modEq_iff_dvd,d,mul_dvd_mul_iff_left (by unfold m;positivity : (m:ℤ)≠0)] at g
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr (Int.modEq_iff_dvd.mpr g)

theorem firstDiff (h:¬i ≡ j [ZMOD (p^l:ℕ)]) :
    ∃ r<l, i ≡ j [ZMOD (p^r:ℕ)] ∧ dig p (p^r) i ≠ dig p (p^r) j := by
  induction l with
  | zero => simp [Int.ModEq] at h
  | succ l ih =>
    by_cases c:i ≡ j [ZMOD (p^l:ℕ)]
    · refine ⟨l,by omega,c,fun e => h ?_⟩
      rw [pow_succ];exact advance c e
    obtain ⟨w,hw,t,r⟩ := ih c
    exact ⟨w,by omega,t,r⟩

theorem ray {s r z c:ZMod p} [NeZero p] (e:j ≡ i [ZMOD m]) (f:k ≡ i [ZMOD m])
    (hj:r-s=(dig p m j-dig p m i)*c) (hk:z-s=(dig p m k-dig p m i)*c) :
    Line p n (loc s i) (loc r j) (loc z k) := by
  have step {t:ℤ} {w:ZMod p} (h:t ≡ i [ZMOD m]) (hw:w-s=(dig p m t-dig p m i)*c) :
      (w.val:ℤ)-s.val ≡ (t/m-i/m)*(c.val:ℤ) [ZMOD p] ∧ t-i=(t/m-i/m)*m := by
    constructor
    · rw [←ZMod.intCast_eq_intCast_iff]
      simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,dig] using hw
    have d := Int.emod_add_mul_ediv t m
    rw [show t%m=i%m from h] at d
    linear_combination (Int.emod_add_mul_ediv i m)-d
  obtain ⟨a,b⟩ := step e hj
  obtain ⟨d,l⟩ := step f hk
  exact ⟨_,_,_,(m:ℤ),a,by change j-i ≡ _ [ZMOD n];rw [b],d,by change k-i ≡ _ [ZMOD n];rw [l]⟩

theorem chase (eq:j ≡ i [ZMOD (3^b:ℕ)]) (ne:¬k ≡ i [ZMOD (3^b:ℕ)]) :
    Line 3 n (loc u i) (loc u j) (loc w k) := by
  obtain ⟨r,h,e,d⟩ := firstDiff ne
  exact ray (c:=(w-u)/(dig 3 (3^r) k-dig 3 (3^r) i)) (baseEq h.le eq) e
    (by rw [digitEq (by decide) h eq]; ring) (by field_simp [sub_ne_zero.mpr d])
end Torus.Duplex.Fair
