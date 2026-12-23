import TorusFiveNeedleForce
namespace Torus.Bridge
open Finset Torus.Strips
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

variable {i j k:I} {u v:ZMod q} {L M : Option (ZMod p) × ZMod p}

theorem final_obstruction (large:10^14≤q) (gap:2*q<p) (up:p≤4*q) :
    tau (q*p) (q^2*p)≠q*(p+1) := by
  intro e
  have hp := Tree.prime p
  have hq := Tree.prime q
  have ex := tau_spec (Nat.mul_pos hq.pos hp.pos) (Nat.mul_pos (Nat.pow_pos hq.pos (n:=2)) hp.pos)
  rw [e] at ex
  obtain ⟨g,cap⟩ := ex
  have H : Board q p g := ⟨by omega,by omega,Fintype.card_fin _,cap⟩
  exact H.contradiction large gap up

omit [Fact q.Prime] [Fact p.Prime] in
theorem two_primes (hq:q.Prime) (hp:p.Prime) (large:10^14≤q) (lt:q<p) :
    exactFormula (q*p)=prediction q p := by
  by_cases near : p<2*q
  · exact outside_window hq hp (by omega) lt (.inl near)
  by_cases high : 4*q≤p
  · exact outside_window hq hp (by omega) lt (.inr (.inl high))
  have gap : 2*q<p := by
    have ne : p≠2*q := by
      intro e
      have dv : q∣p := by rw [e];exact dvd_mul_left _ _
      exact lt.ne ((Nat.dvd_prime hp).mp dv |>.resolve_left hq.ne_one)
    omega
  unfold prediction
  rw [ite_eq_right near]
  let _ : Fact q.Prime := ⟨hq⟩
  let _ : Fact p.Prime := ⟨hp⟩
  have upper : 2*p≤q^2 := by nlinarith
  have lg : Nat.clog q (p+1)=2 := by
    have w := (Nat.clog_le_iff_le_pow hq.one_lt (x:=p+1) (y:=2)).mpr (by omega)
    have v := Nat.clog_le_iff_le_pow hq.one_lt (x:=p+1) (y:=1)
    rw [pow_one] at v
    omega
  rw [lg]
  exact from_test (by omega) gap upper (final_obstruction large gap (by omega))

omit [Fact q.Prime] [Fact p.Prime] in
theorem two_primes_iff (hq:q.Prime) (hp:p.Prime) (large:10^14≤q) (lt:q<p) (M:ℕ) :
    SetPeriod (q*p) M ↔ 0<M ∧ prediction q p ∣ M := by
  rw [period_iff_formula_dvd (hq.one_lt.trans_le (Nat.le_mul_of_pos_right _ hp.pos)),
    two_primes hq hp large lt]

omit [Fact q.Prime] [Fact p.Prime] in
theorem two_primes_least (hq:q.Prime) (hp:p.Prime) (large:10^14≤q) (lt:q<p) :
    IsLeast {M | SetPeriod (q*p) M} (prediction q p) ∧
    ∀ M, SetPeriod (q*p) M → prediction q p ∣ M := by
  rw [←two_primes hq hp large lt]
  exact all_widths _ (hq.one_lt.trans_le (Nat.le_mul_of_pos_right _ hp.pos))

#print axioms two_primes
#print axioms two_primes_iff
#print axioms two_primes_least
end Torus.Bridge
