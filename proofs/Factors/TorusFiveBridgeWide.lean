import TorusFiveBridgePeriod
namespace Torus.Bridge
open Finset Torus.Strips
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

omit [Fact q.Prime] [Fact p.Prime] in
theorem wide (hq:q.Prime) (hp:p.Prime) (large : 25≤q) (gap : 4*q≤p) :
    exactFormula (q*p)=q^(1+Nat.clog q (p+1))*p^2 := by
  have odd : 2<q := by omega
  by_cases r : 12*q+4≤p
  · have g := Linear.formula hq Nat.one_pos hp (Or.inr r) (by rw [pow_one];omega)
    rw [pow_one,formula_odd_prime q hq odd,←pow_add] at g
    have := Nat.clog_pos hq.one_lt (show 1<p+1 by omega)
    rw [show 1+Nat.clog q (p+1)=2+(Nat.clog q (p+1)-1) by omega]
    exact g
  let _ : Fact q.Prime := ⟨hq⟩
  let _ : Fact p.Prime := ⟨hp⟩
  have upper : 2*p≤q^2 := by nlinarith
  have lg : Nat.clog q (p+1)=2 := by
    have w := (Nat.clog_le_iff_le_pow hq.one_lt (x:=p+1) (y:=2)).mpr (by omega)
    have v := Nat.clog_le_iff_le_pow hq.one_lt (x:=p+1) (y:=1)
    rw [pow_one] at v
    omega
  rw [lg]
  exact from_test odd (by omega) upper (obstruction odd gap (test (by omega) gap (by omega)))

omit [Fact q.Prime] [Fact p.Prime] in
theorem wide_iff (hq:q.Prime) (hp:p.Prime) (large : 25≤q) (gap : 4*q≤p) (M:ℕ) :
    SetPeriod (q*p) M ↔ 0<M ∧ (q^(1+Nat.clog q (p+1))*p^2) ∣ M := by
  rw [period_iff_formula_dvd (hq.one_lt.trans_le (Nat.le_mul_of_pos_right _ hp.pos)),
    wide hq hp large gap]

omit [Fact q.Prime] [Fact p.Prime] in
theorem wide_least (hq:q.Prime) (hp:p.Prime) (large : 25≤q) (gap : 4*q≤p) :
    IsLeast {M | SetPeriod (q*p) M} (q^(1+Nat.clog q (p+1))*p^2) ∧
    ∀ M, SetPeriod (q*p) M → (q^(1+Nat.clog q (p+1))*p^2) ∣ M := by
  rw [←wide hq hp large gap]
  exact all_widths _ (hq.one_lt.trans_le (Nat.le_mul_of_pos_right _ hp.pos))

set_option maxRecDepth 4096 in
theorem width7439 : IsLeast {M | SetPeriod 7439 M} 2379565003 ∧
    ∀ M, SetPeriod 7439 M → 2379565003 ∣ M :=
  wide_least (q:=43) (p:=173) (by decide) (by decide) (by decide) (by decide)

theorem width3683 : IsLeast {M | SetPeriod 3683 M} 393370181 ∧
    ∀ M, SetPeriod 3683 M → 393370181 ∣ M :=
  wide_least (q:=29) (p:=127) (by decide) (by decide) (by decide) (by decide)

#print axioms wide
#print axioms wide_iff
#print axioms wide_least
#print axioms width7439
#print axioms width3683
end Torus.Bridge
