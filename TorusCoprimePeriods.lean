import TorusTransfer

/-! Any period at a product of coprime widths is a period at each factor. -/
namespace Torus

variable {u v n L : ℕ}

theorem coprime_period_left (hu : 1 < u) (hv : 0 < v) (co : u.Coprime v)
    (h : SetPeriod (u*v) L) : SetPeriod u L := by
  have up : 0 < u := by omega
  have hm := hu.trans_le (Nat.le_mul_of_pos_right _ hv)
  have hl := (setPeriod_iff hm).mp h
  have cop : (period u).Coprime v := by
    apply Nat.coprime_of_dvd
    intro q hq hd
    exact hq.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left (prime_of_period hq hd) co)
  have eq (n : ℕ) (hn : 0 < n) (div : n ∣ period u) : tau (u*v) n = tau u n := by
    rw [transpose_tau (Nat.mul_pos up hv) hn,
      strip _ _ _ hn up hv ((Nat.Coprime.of_dvd_left div cop).mul_left co),
      transpose_tau hn up]
  have red (n : ℕ) (hn : 0 < n) : tau u n = tau u (Nat.gcd n L) := by
    have d := Nat.gcd_dvd_right n (period u)
    have pos := Nat.gcd_pos_of_pos_left (period u) hn
    rw [reduce_height u n hu hn,← eq _ pos d, hl.reduce hm pos,
      eq _ (Nat.gcd_pos_of_pos_left _ pos) ((Nat.gcd_dvd_left _ _).trans d),
      Nat.gcd_assoc,Nat.gcd_comm (period u) L,← Nat.gcd_assoc,
      ← reduce_height u (Nat.gcd n L) hu (Nat.gcd_pos_of_pos_left L hn)]
  refine (setPeriod_iff hu).mpr ⟨hl.1,fun n hn => ?_⟩
  rw [red _ (Nat.add_pos_left hn _),Nat.gcd_add_self_left,← red n hn]

theorem period_coprime_dvd (hu : 1 < u) (hv : 1 < v) (co : u.Coprime v) :
    exactFormula u * exactFormula v ∣ exactFormula (u*v) := by
  have u0 : 0 < u := by omega
  have v0 : 0 < v := by omega
  have hm := hu.trans_le (Nat.le_mul_of_pos_right _ v0)
  have h := (all_widths (u*v) hm).1.1
  have prime {w q : ℕ} (hw : 1 < w) (hq : q.Prime) (d : q ∣ exactFormula w) : q ∣ w := by
    exact prime_of_period hq (d.trans ((formula_period _ hw).2 (period w)
      ⟨period_pos _,fun n hn => periodic _ n hw hn⟩))
  have c : (exactFormula u).Coprime (exactFormula v) := by
    apply Nat.coprime_of_dvd
    intro q hq du dv
    exact hq.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left (prime hu hq du) co)
      (prime hv hq dv)
  apply c.mul_dvd_of_dvd_of_dvd
  · exact (all_widths u hu).2 _ (coprime_period_left hu v0 co h)
  · exact (all_widths v hv).2 _ (coprime_period_left hv u0 co.symm (by rw [Nat.mul_comm v u]; exact h))

#print axioms coprime_period_left
#print axioms period_coprime_dvd
end Torus
