import TorusFiveArborOrbitRayBandFilter
namespace Torus.Indicator
open Finset
variable {a b d m n k p q t j r l h s u v T:ℕ}


/-- Does some primary width projection attain equality? -/
def Saturated (m n:ℕ) : Prop :=
  ∃q a r:ℕ,q.Prime ∧ 0<a ∧ 0<r ∧ r.Coprime q ∧ m=r*q^a ∧
    tau m n=q^a*tau r n

def Repeats (m T:ℕ) : Prop :=
  0<T ∧ ∀n,0<n → (Saturated m (n+T) ↔ Saturated m n)

theorem one_width (hn:0<n):tau 1 n=2:=by
  rw [transpose_tau Nat.one_pos hn,one_column hn]

theorem tau_pos (hr:0<r) (hn:0<n):0<tau r n:=by
  by_cases D:r=1
  · rw [D,one_width hn];decide
  have H:=mono_height (by omega:1<r) Nat.one_pos (one_dvd n)
  rw [one_column hr] at H
  omega

theorem strip_width (hm:0<m) (hn:0<n) (hv:0<v)
    (C:m.Coprime v) (V:n.Coprime v):
    tau (m*v) n=tau m n:=by
  rw [transpose_tau (Nat.mul_pos hm hv) hn,strip _ _ _ hn hm hv (V.mul_left C),
    transpose_tau hn hm]

theorem active (Q:q.Prime) (ha:0<a) (hr:0<r) (C:r.Coprime q) (hn:0<n)
    (E:tau (r*q^a) n=q^a*tau r n):q∣n:=by
  by_contra D
  have V:=(Q.coprime_iff_not_dvd.mpr D).symm.pow_right a
  rw [strip_width hr hn (Nat.pow_pos Q.pos) (C.pow_right _) V] at E
  have B:=Nat.mul_lt_mul_of_pos_right (Nat.one_lt_pow ha.ne' Q.one_lt) (tau_pos hr hn)
  rw [one_mul,E.symm] at B
  exact B.false

theorem projection (Q:q.Prime) (hr:0<r) (hn:0<n) (a:ℕ):
    tau (r*q^a) n≤q^a*tau r n:=
  tau_mul_upper hr hn (Nat.pow_pos Q.pos)

end Torus.Indicator
