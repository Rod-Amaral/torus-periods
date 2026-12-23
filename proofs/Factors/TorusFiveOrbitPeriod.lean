import TorusFiveOrbitNeed
namespace Torus.Bridge
open Finset Torus.Strips
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

variable {i j k:I} {u v:ZMod q} {L M : Option (ZMod p) × ZMod p}

theorem Board.no_board (h:Board q p f) (large:40000≤q) (gap:2*q<p) (up:p≤4*q) : False := by
  have b := test_mid (by omega) gap.le up
  have light (u:Q) (_:u∈univ) : (pile f u).card≤2 := by
    by_contra! thick
    have a := h.needs thick (by omega)
    have d := h.notable_limit b large gap up u
    omega
  have count := sum_le_sum light
  unfold pile at count
  rw [sum_card_fiberwise_eq_card_filter _ univ (fun i => low q (f i)),
    filter_true_of_mem (fun i _ => mem_univ _),(h.spectrum 0 0).1,sum_const,card_univ,
    ZMod.card,smul_eq_mul] at count
  omega

theorem blocked (large:40000≤q) (gap:2*q<p) (up:p≤4*q) :
    tau (q*p) (q^2*p)≠q*(p+1) := by
  intro e
  have hp := Tree.prime p
  have hq := Tree.prime q
  have ex := tau_spec (Nat.mul_pos hq.pos hp.pos) (Nat.mul_pos (Nat.pow_pos hq.pos (n:=2)) hp.pos)
  rw [e] at ex
  obtain ⟨g,cap⟩ := ex
  have H : Board q p g := ⟨by omega,by omega,Fintype.card_fin _,cap⟩
  exact H.no_board large gap up

omit [Fact q.Prime] [Fact p.Prime] in
theorem semiprime (hq:q.Prime) (hp:p.Prime) (large:40000≤q) (lt:q<p) :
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
  exact from_test (by omega) gap upper (blocked large gap (by omega))

omit [Fact q.Prime] [Fact p.Prime] in
theorem semiprime_iff (hq:q.Prime) (hp:p.Prime) (large:40000≤q) (lt:q<p) (M:ℕ) :
    SetPeriod (q*p) M ↔ 0<M ∧ prediction q p ∣ M := by
  rw [period_iff_formula_dvd (hq.one_lt.trans_le (Nat.le_mul_of_pos_right _ hp.pos)),
    semiprime hq hp large lt]

omit [Fact q.Prime] [Fact p.Prime] in
theorem semiprime_least (hq:q.Prime) (hp:p.Prime) (large:40000≤q) (lt:q<p) :
    IsLeast {M | SetPeriod (q*p) M} (prediction q p) ∧
    ∀ M, SetPeriod (q*p) M → prediction q p ∣ M := by
  rw [←semiprime hq hp large lt]
  exact all_widths _ (hq.one_lt.trans_le (Nat.le_mul_of_pos_right _ hp.pos))

#print axioms semiprime
#print axioms semiprime_iff
#print axioms semiprime_least
end Torus.Bridge
