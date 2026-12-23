import TorusFiveStripPeriod
namespace Torus.Strips
variable {q p : ℕ}

theorem gap_six (large : 54≤q) (d : q+6≤p) (near : p<2*q) : Gap q p := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le d
  have tsmall : t<q := by omega
  have big : 9*q+34+3*t ≤ q*q := by nlinarith
  have pos : 52*q+96<q*q := by nlinarith
  have one : 1≤q := by omega
  have two : 2≤q := by omega
  unfold Gap
  zify [one,two] at big pos ⊢
  nlinarith [mul_le_mul_of_nonneg_right big (Int.natCast_nonneg t)]

theorem gap_far (d : q+17≤p) (near : p<2*q) : Gap q p := by
  have h : q*q+13*q ≤ (q-2)*p := by
    have e : (q-2)+2=q := by omega
    nlinarith [Nat.mul_le_mul_left q d,congrArg (fun x => x*p) e]
  have k : 3*p*p < 13*q*(q-1) := by
    have e : q-1+1=q := by omega
    have : 17≤q := by omega
    nlinarith [congrArg (fun x => x*q) e]
  unfold Gap
  exact lt_of_lt_of_le (Nat.add_lt_add_left k _) (by rw [←add_mul]; exact Nat.mul_le_mul_right _ h)

theorem close_primes (hq : q.Prime) (hp : p.Prime) (near : p<2*q)
    (bounds : (54≤q ∧ q+6≤p) ∨ q+17≤p) :
    exactFormula (q*p)=(q*p)^3 := by
  let _ : Fact q.Prime := ⟨hq⟩
  let _ : Fact p.Prime := ⟨hp⟩
  have large : 17≤q := by omega
  exact formula (by omega) (by omega) near
    (bounds.elim (fun h => gap_six h.1 h.2 near) (fun d => gap_far d near)) (by nlinarith)

theorem close_iff (hq : q.Prime) (hp : p.Prime) (near : p<2*q)
    (bounds : (54≤q ∧ q+6≤p) ∨ q+17≤p) (M : ℕ) :
    SetPeriod (q*p) M ↔ 0<M ∧ (q*p)^3 ∣ M := by
  rw [period_iff_formula_dvd (hq.one_lt.trans_le (Nat.le_mul_of_pos_right _ hp.pos)),
    close_primes hq hp near bounds]

#print axioms gap_six
#print axioms close_primes
#print axioms close_iff
end Torus.Strips
