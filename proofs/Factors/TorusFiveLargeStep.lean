import TorusFiveUnitaryFactor
import TorusLinearPrime

/-! Adding one large prime to an otherwise arbitrary width. -/
namespace Torus.Extension
variable {q a p r s b k i : ℕ}

theorem big_prime (hp : p.Prime) (hr : 0 < r) (hs : 0 < s) (co : (r*s).Coprime p)
    (large : 2*r < p) (hi : 2 ≤ i) :
    tau (r*p) (s*p^i) = p * tau r s := by
  have odd : 2 < p := by omega
  have h := stabilize r s p 1 i 1 hp Nat.one_pos hr hs co (by rw [pow_one];exact large.le)
    (by rw [cost,ite_eq_right odd.ne'];exact hi)
  simpa only [pow_one] using h

theorem plane_bound (hp : p.Prime) (hr : 0 < r) (hs : 0 < s) (co : (r*s).Coprime p)
    (odd : 2 < p) : tau (r*p) (s*p) ≤ r*(p+1) := by
  have hc := (co.mul_right co).symm
  obtain ⟨_,h,le⟩ := upper hp.pos hp.pos hr hs hc
    (tau_spec (Nat.mul_pos hp.pos hr) (Nat.mul_pos hp.pos hs))
  have b := le.trans (Nat.mul_le_mul_left _ (le_tau hp.pos h))
  rwa [plane p hp odd,mul_comm p r,mul_comm p s] at b

theorem at_height (hq : q.Prime) (ha : 0 < a) (hp : p.Prime) (hr : 0 < r) (hs : 0 < s)
    (qr : (r*p*s).Coprime q) (pr : (r*s).Coprime p)
    (large : 2*(r*q^a) < p)
    (count : r*(p+1) ≤ q^(k+1)) (full : tau (q^a) (q^b) = 2*q^a) (i : ℕ) :
    tau (r*p*q^a) (s*p^i*q^(b+k)) = q^a * tau (r*p) (s*p^i) := by
  let _ : Fact q.Prime := ⟨hq⟩
  have rt : (r*s).Coprime q := qr.of_dvd_left (Nat.mul_dvd_mul (dvd_mul_right r p) (dvd_refl s))
  have odd : 2 < p := (Nat.mul_le_mul_left 2 (show 1 ≤ r*q^a from
    Nat.mul_pos hr (Nat.pow_pos hq.pos))).trans_lt large
  have small := (tau_bound r s).trans (show 2*r ≤ q^(k+1) from
    le_trans (by rw [mul_comm 2];exact Nat.mul_le_mul_left r (by omega)) count)
  have qp : q.Coprime p := (qr.of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_left p r) s)).symm
  have core := Transfer.product r s a b k ha hr hs rt small full
  have cp : (r*q^a*(s*q^(b+k))).Coprime p := by
    rw [mul_mul_mul_comm r (q^a)]
    exact pr.mul_left ((qp.pow_left a).mul_left (qp.pow_left (b+k)))
  have ra := Nat.mul_pos hr (Nat.pow_pos hq.pos (n:=a))
  have sb := Nat.mul_pos hs (Nat.pow_pos hq.pos (n:=b+k))
  rcases i with _|i
  · rw [pow_zero,mul_one,mul_right_comm r p,transpose_tau (Nat.mul_pos ra hp.pos) sb,
      strip _ _ _ sb ra hp.pos (by rw [mul_comm];exact cp),transpose_tau sb ra,core,
      transpose_tau (Nat.mul_pos hr hp.pos) hs,strip _ _ _ hs hr hp.pos (by rw [mul_comm];exact pr),
      transpose_tau hs hr]
  rcases i with _|i
  · rw [pow_one]
    have h := qr.mul_left qp.symm
    rw [mul_assoc (r*p)] at h
    exact Transfer.product (r*p) (s*p) a b k ha (Nat.mul_pos hr hp.pos)
      (Nat.mul_pos hs hp.pos) h ((plane_bound hp hr hs pr odd).trans count) full
  have lo : 2*r < p := (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq.pos))).trans_lt large
  rw [mul_right_comm r p,mul_right_comm s (p^(i+2)),big_prime hp ra sb cp large (by omega),
    big_prime hp hr hs pr lo (by omega),core,mul_left_comm p]

#print axioms at_height
end Torus.Extension
