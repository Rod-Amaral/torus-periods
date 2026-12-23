import TorusFiveStripOuter
namespace Torus.Strips
open Finset
variable {q p : ℕ}

theorem below_four [Fact q.Prime] [Fact p.Prime] (large : 21≤q) (d : q+4≤p) (near : p<2*q) :
    tau (q*p) (q^2*p^2) < 2*(q*p) := by
  have odd : 2<q := by omega
  have lt : q<p := by omega
  apply lt_of_le_of_ne (tau_bound _ _)
  intro e
  have hp := Tree.prime p
  have hq := Tree.prime q
  have ex := tau_spec (Nat.mul_pos hq.pos hp.pos) (Nat.mul_pos (Nat.pow_pos hq.pos (n:=2))
    (Nat.pow_pos hp.pos (n:=2)))
  rw [e] at ex
  obtain ⟨g,cap⟩ := ex
  have co := (Nat.coprime_primes hq hp).mpr lt.ne
  have c := co.mul_right (co.pow_right 2)
  have board : Grid q p g := by
    refine ⟨odd,odd.trans lt,Fintype.card_fin _,?_⟩
    intro i j k ij ik jk L R
    exact cap i j k ij ik jk ((Torus.split (c.mul_left (c.pow_left 2)) _ _ _).mpr ⟨L,R⟩)
  exact board.inconsistent large d near

theorem four (hq' : q.Prime) (hp' : p.Prime) (largeQ : 21≤q) (d : q+4≤p) (near : p<2*q) : exactFormula (q*p)=(q*p)^3 := by
  let _ : Fact q.Prime := ⟨hq'⟩
  let _ : Fact p.Prime := ⟨hp'⟩
  have b := below_four largeQ d near
  have odd : 2<q := by omega
  have lt : q<p := by omega
  have ok : 2*p≤q^2 := by nlinarith
  have large : 2*q≤p^2 := by nlinarith
  have v := jump odd (odd.trans lt) lt.ne large b
  rw [mul_comm q p,mul_comm (q^2)] at b
  have w := jump (odd.trans lt) odd lt.ne' ok b
  rw [mul_comm p q] at w
  have hp := Tree.prime p
  have hq := Tree.prime q
  have primes : (q*p).primeFactors={q,p} := by
    rw [Nat.primeFactors_mul hq.ne_zero hp.ne_zero,hq.primeFactors,hp.primeFactors,singleton_union]
  rw [exactFormula,primes,prod_insert (by simpa using lt.ne),prod_singleton,v,w,mul_pow]

theorem four_iff (hq : q.Prime) (hp : p.Prime) (large : 21≤q) (d : q+4≤p)
    (near : p<2*q) (M : ℕ) :
    SetPeriod (q*p) M ↔ 0<M ∧ (q*p)^3 ∣ M := by
  rw [period_iff_formula_dvd (hq.one_lt.trans_le (Nat.le_mul_of_pos_right _ hp.pos)),
    four hq hp large d near]

theorem four_least (hq : q.Prime) (hp : p.Prime) (large : 21≤q) (d : q+4≤p)
    (near : p<2*q) :
    IsLeast {M | SetPeriod (q*p) M} ((q*p)^3) ∧
    ∀ M, SetPeriod (q*p) M → (q*p)^3 ∣ M := by
  rw [←four hq hp large d near]
  exact all_widths _ (hq.one_lt.trans_le (Nat.le_mul_of_pos_right _ hp.pos))

theorem width1517 : IsLeast {M | SetPeriod 1517 M} 3491055413 ∧
    ∀ M, SetPeriod 1517 M → 3491055413 ∣ M :=
  four_least (q:=37) (p:=41) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem width667 : IsLeast {M | SetPeriod 667 M} 296740963 ∧
    ∀ M, SetPeriod 667 M → 296740963 ∣ M :=
  four_least (q:=23) (p:=29) (by decide) (by decide) (by decide) (by decide) (by decide)

#print axioms below_four
#print axioms four
#print axioms four_iff
#print axioms four_least
#print axioms width1517
#print axioms width667
end Torus.Strips
