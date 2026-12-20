import Torus

/-!
A finite test for the least period. The witnesses to a candidate period
only require maxima at divisors of the explicit period.
-/
namespace Torus

def IsPeriod (m M : ℕ) : Prop :=
  0 < M ∧ ∀ n : ℕ, 0 < n → tau m (n+M) = tau m n

def Passes (m M : ℕ) : Prop :=
  M ∣ period m ∧ ∀ d : ℕ, d ∣ period m → tau m d = tau m (Nat.gcd d M)

variable {m M N n : ℕ}

theorem mono_height (hm : 1 < m) (hn : 0 < n) (hd : n ∣ N) : tau m n ≤ tau m N := by
  obtain ⟨f,h⟩ := tau_spec (show 0 < m by omega) hn
  apply le_tau (by omega)
  refine ⟨f, ?_⟩
  intro i j k ij ik jk
  rintro ⟨a,b,u,v,hx,hy,hz,hw⟩
  exact h i j k ij ik jk ⟨a,b,u,v,hx,hy.of_dvd (Int.ofNat_dvd.mpr hd),
    hz,hw.of_dvd (Int.ofNat_dvd.mpr hd)⟩

theorem IsPeriod.multiple (h : IsPeriod m M) (hn : 0 < n) (k : ℕ) :
    tau m (n + M*k) = tau m n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,h.2 _ (by omega),ih]

/-- A monotone function under divisibility, with additive period M,
depends only on the gcd with M. Use a large multiple of n congruent
to gcd(n,M) modulo M to sandwich the two values. -/
theorem IsPeriod.reduce (h : IsPeriod m M) (hm : 1 < m) (hn : 0 < n) :
    tau m n = tau m (Nat.gcd n M) := by
  have pos := Nat.gcd_pos_of_pos_left M hn
  apply le_antisymm _ (mono_height hm pos (Nat.gcd_dvd_left n M))
  obtain ⟨x,hx,hg⟩ := Nat.chineseRemainder' (n:=n) (m:=M)
    (show 0 ≡ Nat.gcd n M [MOD Nat.gcd n M] from Nat.modulus_modEq_zero.symm)
  have he : Nat.gcd n M ≡ x + n*M [MOD M] := Nat.modEq_add_mul_modulus_iff.mpr hg.symm
  have le : Nat.gcd n M ≤ x+n*M := by
    have := Nat.le_of_dvd hn (Nat.gcd_dvd_left n M)
    have := Nat.le_mul_of_pos_right n h.1
    omega
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' le).mp he
  have hd : n ∣ x + n*M :=
    Nat.dvd_add (Nat.modEq_zero_iff_dvd.mp hx) (Nat.dvd_mul_right _ _)
  rw [show x+n*M = Nat.gcd n M + M*k by omega] at hd
  exact (mono_height hm hn hd).trans_eq (h.multiple pos k)

theorem IsPeriod.gcd (a : IsPeriod m M) (b : IsPeriod m N) (hm : 1 < m) :
    IsPeriod m (Nat.gcd M N) := by
  have red (x : ℕ) (hx : 0 < x) : tau m x = tau m (Nat.gcd x (Nat.gcd M N)) := by
    rw [a.reduce hm hx, b.reduce hm (Nat.gcd_pos_of_pos_left M hx),Nat.gcd_assoc]
  refine ⟨Nat.gcd_pos_of_pos_left _ a.1, fun x hx => ?_⟩
  rw [red _ (Nat.add_pos_left hx _),Nat.gcd_add_self_left,← red _ hx]

theorem finite_test (hm : 1 < m) : Passes m M ↔ M ∣ period m ∧ IsPeriod m M := by
  constructor
  · rintro ⟨hd,h⟩
    have red (x : ℕ) (hx : 0 < x) : tau m x = tau m (Nat.gcd x M) := by
      rw [reduce_height m x hm hx,h _ (Nat.gcd_dvd_right x (period m)),Nat.gcd_assoc,
        Nat.gcd_eq_right hd]
    refine ⟨hd, Nat.pos_of_dvd_of_pos hd (period_pos m), fun x hx => ?_⟩
    rw [red _ (Nat.add_pos_left hx _), Nat.gcd_add_self_left, ← red _ hx]
  · rintro ⟨hd,h⟩
    exact ⟨hd, fun d dd => h.reduce hm (Nat.pos_of_dvd_of_pos dd (period_pos m))⟩

/-- The smallest passing divisor is the least positive period and divides
every period. The statement does not require the table to be injective. -/
theorem least_period (m : ℕ) (hm : 1 < m) :
    ∃ L, IsLeast {M | Passes m M} L ∧ IsLeast {M | IsPeriod m M} L ∧
      ∀ M, IsPeriod m M → L ∣ M := by
  classical
  have hp : IsPeriod m (period m) := ⟨period_pos m, fun n hn => periodic m n hm hn⟩
  have ex : ∃ L, IsPeriod m L := ⟨_,hp⟩
  let L := Nat.find ex
  have hl : IsPeriod m L := Nat.find_spec ex
  have dvd (M : ℕ) (h : IsPeriod m M) : L ∣ M := by
    have eq : L = Nat.gcd L M := le_antisymm (Nat.find_min' ex (hl.gcd h hm))
      (Nat.le_of_dvd hl.1 (Nat.gcd_dvd_left _ _))
    exact eq ▸ Nat.gcd_dvd_right L M
  refine ⟨L, ⟨(finite_test hm).mpr ⟨dvd _ hp,hl⟩, ?_⟩,
    ⟨hl, fun _ h => Nat.find_min' ex h⟩,dvd⟩
  intro M h
  exact Nat.find_min' ex ((finite_test hm).mp h).2

#print axioms least_period
end Torus
