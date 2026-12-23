import TorusFiveArborOrbitRayCastleFactors
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}


/- The decomposition of the height by powers of p follows TorusFiveMixHeight. -/
theorem slice (hq : q.Prime) (ha : 0 < a) (hp : p.Prime) (hr : 0 < r) (hs : 0 < s)
    (qr : (r*p*s).Coprime q) (pr : (r*s).Coprime p)
    (large : 2*(r*q^a) < p)
    (count : 2*r ≤ q^(k+1))
    (cover : q^(k+1)<tau (r*p) (s*p) →
      q^a*tau (r*p) (s*p)≤tau (r*p*q^a) (s*p*q^(b+k))) (full : tau (q^a) (q^b) = 2*q^a) (i : ℕ) :
    tau (r*p*q^a) (s*p^i*q^(b+k)) = q^a * tau (r*p) (s*p^i) := by
  let _ : Fact q.Prime := ⟨hq⟩
  have rt : (r*s).Coprime q := qr.of_dvd_left (Nat.mul_dvd_mul (dvd_mul_right r p) (dvd_refl s))
  have odd : 2 < p := (Nat.mul_le_mul_left 2 (show 1 ≤ r*q^a from
    Nat.mul_pos hr (Nat.pow_pos hq.pos))).trans_lt large
  have small := (tau_bound r s).trans count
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
    rcases le_or_gt (tau (r*p) (s*p)) (q^(k+1)) with c|c
    · exact Transfer.product (r*p) (s*p) a b k ha (Nat.mul_pos hr hp.pos)
        (Nat.mul_pos hs hp.pos) h c full
    exact le_antisymm (amplify_bound hq (Nat.mul_pos hr hp.pos) (Nat.mul_pos hs hp.pos) h a (b+k))
      (cover c)
  have lo : 2*r < p := (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq.pos))).trans_lt large
  rw [mul_right_comm r p,mul_right_comm s (p^(i+2)),big_prime hp ra sb cp large (by omega),
    big_prime hp hr hs pr lo (by omega),core,mul_left_comm p]

end Torus.High
