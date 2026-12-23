import TorusFiveArborOrbitRayCutMarked
namespace Torus.ArcHeight
open Finset Cutoff Indicator
variable {a b d m n k p q t j r l h s u v T:ℕ}


/-- A single, explicitly chosen cutoff at every height. -/
theorem marked_iff (Q:q.Prime) (A:0<a) (P:p.Prime) (V:2<p) (C:q.Coprime p)
    (S:Sparse (q^a) p):
    Returns (Mark q a p) T ↔ SetPeriod (q^a*p) T:=
  ⟨fun H=>plane_only Q A P V C S (mark_top Q A P V C H) (fun _=>mark_plane Q A P V C H),
    mark_of_full Q A P V C⟩

theorem marked_semiprime (Q:q.Prime) (P:p.Prime) (gap:q<p):
    Returns (Mark q 1 p) T ↔ SetPeriod (q*p) T:=by
  have C:=(Nat.coprime_primes Q P).mpr gap.ne
  have :=Q.two_le
  simpa only [pow_one] using marked_iff (T:=T) Q Nat.one_pos P (by omega) C
    (by rw [pow_one];exact sparse_prime Q gap)

theorem marked_far (Q:q.Prime) (A:0<a) (P:p.Prime) (big:2*q^a<p):
    Returns (Mark q a p) T ↔ SetPeriod (q^a*p) T:=by
  have G:=Nat.le_self_pow A.ne' q
  have :=Q.two_le
  have C:=(Nat.coprime_primes Q P).mpr (by omega)
  exact marked_iff Q A P (by omega) C (sparse_large big.le)

theorem marked_least (Q:q.Prime) (A:0<a) (P:p.Prime) (V:2<p) (C:q.Coprime p)
    (S:Sparse (q^a) p):
    IsLeast {r|Returns (Mark q a p) r} (exactFormula (q^a*p)) ∧
      ∀T,Returns (Mark q a p) T ↔ 0<T ∧ exactFormula (q^a*p)∣T:=by
  have K:=P.one_lt.trans_le (Nat.le_mul_of_pos_left _ (Nat.pow_pos Q.pos (n:=a)))
  have F (r:ℕ):Returns (Mark q a p) r ↔ 0<r ∧ exactFormula (q^a*p)∣r:=
    (marked_iff Q A P V C S).trans (period_iff_formula_dvd K)
  exact ⟨⟨(F _).mpr ⟨(formula_period _ K).1.1.1,dvd_rfl⟩,
    fun r H=>Nat.le_of_dvd H.1 ((F r).mp H).2⟩,F⟩

end Torus.ArcHeight
