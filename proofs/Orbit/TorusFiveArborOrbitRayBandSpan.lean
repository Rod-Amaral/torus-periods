import TorusFiveArborOrbitRayBandBaseAny
namespace Torus.Cutoff
open Finset
variable {a b d m n k p q t j r l h:ℕ}

open Digits Ovals Extension
variable {S T s u v e w:ℕ}


/- The three height cases follow TorusFiveLargeStep. The middle case uses only
   the arithmetic cutoff observations strictly above the ordinary capacity. -/
variable {i:ℕ}

theorem tests_height (hq : q.Prime) (ha : 0 < a) (hp : p.Prime) (hr : 0 < r) (hs : 0 < s)
    (qr : (r*p*s).Coprime q) (pr : (r*s).Coprime p)
    (large : 2*(r*q^a) < p)
    (count : 2*r ≤ q^(k+1)) (D:T.factorization q≤b+k)
    (H:∀u:ℕ,q^(k+1)<u → u≤r*(p+1) → Period (r*p*q^a) (q^a*u) T) (full : tau (q^a) (q^b) = 2*q^a) (i : ℕ) :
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
    rcases le_or_gt (tau (r*p) (s*p)) (q^(k+1)) with U|U
    · exact Transfer.product (r*p) (s*p) a b k ha (Nat.mul_pos hr hp.pos)
        (Nat.mul_pos hs hp.pos) h U full
    exact restore_one hq ha (Nat.mul_pos hr hp.pos)
      (qr.of_dvd_left (dvd_mul_right ..)) (Nat.mul_pos hs hp.pos) h
      (H _ U (plane_bound hp hr hs pr odd)) D
  have lo : 2*r < p := (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq.pos))).trans_lt large
  rw [mul_right_comm r p,mul_right_comm s (p^(i+2)),big_prime hp ra sb cp large (by omega),
    big_prime hp hr hs pr lo (by omega),core,mul_left_comm p]

theorem mixed_tests (hq : q.Prime) (ha : 0 < a) (hp : p.Prime) (hr : 0 < r)
    (qr : (r*p).Coprime q) (pr : r.Coprime p)
    (large : 2*(r*q^a) < p)
    (count : 2*r ≤ q^(k+1)) (D:T.factorization q≤b+k)
    (H:∀u:ℕ,q^(k+1)<u → u≤r*(p+1) → Period (r*p*q^a) (q^a*u) T) (full : tau (q^a) (q^b) = 2*q^a) :
    Amplifies (r*p) q a (b+k) := by
  intro s hd
  have ps := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (period_pos _)
  have cq := divisor_coprime hq qr hd
  let t := ordCompl[p] s
  have ht : 0 < t := Nat.ordCompl_pos p ps.ne'
  have ct := cq.of_dvd_left (Nat.mul_dvd_mul_left (r*p) (Nat.ordCompl_dvd s p))
  have cp := pr.mul_left (Nat.coprime_ordCompl hp ps.ne').symm
  have eq : t * p^(s.factorization p) = s := Nat.div_mul_cancel (Nat.ordProj_dvd s p)
  have x := tests_height hq ha hp hr ht ct cp large count D H full (s.factorization p)
  rwa [eq] at x

end Torus.Cutoff
