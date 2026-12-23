import TorusFiveWaveScarcity
namespace Torus.Bridge
open Finset Torus.Strips
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

omit [Fact q.Prime] [Fact p.Prime] in
theorem test_mid (large : 15≤q) (gap : 2*q≤p) (up : p≤4*q) : Test q p := by
  have one : 1≤q := by omega
  unfold Test
  zify [one] at large gap up ⊢
  have a : 0 ≤ (q:ℤ)^2-10*q-1 := by nlinarith
  have b : 0 < (q:ℤ)^2-14*q-2 := by nlinarith
  nlinarith [mul_nonneg a (sub_nonneg.mpr gap),
    mul_nonneg (sub_nonneg.mpr up) (sub_nonneg.mpr gap),
    mul_pos (show (0:ℤ)<q by omega) b]

theorem mid_obstruction (large:15≤q) (gap : 2*q<p) (up:p≤4*q)
    (thin:2*(38*p+6)^2<(p+1-2*q)^3) :
    tau (q*p) (q^2*p)≠q*(p+1) := by
  intro e
  have hp := Tree.prime p
  have hq := Tree.prime q
  have ex := tau_spec (Nat.mul_pos hq.pos hp.pos) (Nat.mul_pos (Nat.pow_pos hq.pos (n:=2)) hp.pos)
  rw [e] at ex
  obtain ⟨g,cap⟩ := ex
  have H : Board q p g := ⟨by omega,by omega,Fintype.card_fin _,cap⟩
  exact Nat.not_lt_of_ge (H.scarcity (test_mid large gap.le up)) thin

omit [Fact q.Prime] [Fact p.Prime] in
theorem beyond (hq:q.Prime) (hp:p.Prime) (large : 25≤q) (gap : 2*q<p)
    (thin:2*(38*p+6)^2<(p+1-2*q)^3) :
    exactFormula (q*p)=q^(1+Nat.clog q (p+1))*p^2 := by
  by_cases high : 4*q≤p
  · exact wide hq hp large high
  let _ : Fact q.Prime := ⟨hq⟩
  let _ : Fact p.Prime := ⟨hp⟩
  have upper : 2*p≤q^2 := by nlinarith
  have lg : Nat.clog q (p+1)=2 := by
    have w := (Nat.clog_le_iff_le_pow hq.one_lt (x:=p+1) (y:=2)).mpr (by omega)
    have v := Nat.clog_le_iff_le_pow hq.one_lt (x:=p+1) (y:=1)
    rw [pow_one] at v
    omega
  rw [lg]
  exact from_test (by omega) gap upper (mid_obstruction (by omega) gap (by omega) thin)

omit [Fact q.Prime] [Fact p.Prime] in
theorem beyond_iff (hq:q.Prime) (hp:p.Prime) (large : 25≤q) (gap : 2*q<p)
    (thin:2*(38*p+6)^2<(p+1-2*q)^3) (M:ℕ) :
    SetPeriod (q*p) M ↔ 0<M ∧ (q^(1+Nat.clog q (p+1))*p^2) ∣ M := by
  rw [period_iff_formula_dvd (hq.one_lt.trans_le (Nat.le_mul_of_pos_right _ hp.pos)),
    beyond hq hp large gap thin]

omit [Fact q.Prime] [Fact p.Prime] in
theorem beyond_least (hq:q.Prime) (hp:p.Prime) (large : 25≤q) (gap : 2*q<p)
    (thin:2*(38*p+6)^2<(p+1-2*q)^3) :
    IsLeast {M | SetPeriod (q*p) M} (q^(1+Nat.clog q (p+1))*p^2) ∧
    ∀ M, SetPeriod (q*p) M → (q^(1+Nat.clog q (p+1))*p^2) ∣ M := by
  rw [←beyond hq hp large gap thin]
  exact all_widths _ (hq.one_lt.trans_le (Nat.le_mul_of_pos_right _ hp.pos))

#print axioms beyond
#print axioms beyond_iff
#print axioms beyond_least
end Torus.Bridge
