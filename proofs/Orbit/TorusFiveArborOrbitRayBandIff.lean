import TorusFiveArborOrbitRayBand
namespace Torus.Cutoff
open Finset
variable {a b d m n k p q t j r l h:ℕ}


def Edge (m h n q:ℕ):Prop := 0<n ∧ q.Prime ∧ tau m n<h ∧ h≤tau m (n*q)

theorem minimal_success (hn:0<n) (H:h≤tau m n):
    ∃d:ℕ,0<d ∧ d∣n ∧ h≤tau m d ∧
      ∀q:ℕ,q.Prime → q∣d → Edge m h (d/q) q:=by
  classical
  have E:∃d:ℕ,0<d ∧ d∣n ∧ h≤tau m d:=⟨n,hn,dvd_rfl,H⟩
  let d:=Nat.find E
  obtain ⟨D,V,W⟩:=Nat.find_spec E
  refine ⟨d,D,V,W,fun q Q R=>?_⟩
  have A:0<d/q:=Nat.div_pos (Nat.le_of_dvd D R) Q.pos
  have B:d/q<d:=Nat.div_lt_self D Q.one_lt
  refine ⟨A,Q,?_,by rwa [Nat.div_mul_cancel R]⟩
  by_contra! L
  exact Nat.find_min E B ⟨A,(Nat.div_dvd_of_dvd R).trans V,L⟩

theorem edges_descend (hm:1<m) (hr:0<r)
    (H:∀n q,Edge m h n q → n.factorization q<r.factorization q)
    (hn:0<n) (A:h≤tau m n) (B:n.gcd r∣k):h≤tau m k:=by
  obtain ⟨d,D,V,W,Y⟩:=minimal_success hn A
  have F:d∣r:=by
    apply (Nat.factorization_le_iff_dvd D.ne' hr.ne').mp
    intro q
    by_cases Q:q.Prime
    · by_cases T:q∣d
      · have X:=H _ _ (Y q Q T)
        have E:=Nat.factorization_div T
        rw [E,Finsupp.tsub_apply,Q.factorization_self] at X
        omega
      rw [Nat.factorization_eq_zero_of_not_dvd T]
      exact Nat.zero_le _
    rw [Nat.factorization_eq_zero_of_not_prime _ Q]
    exact Nat.zero_le _
  exact W.trans (mono_height hm D ((Nat.dvd_gcd V F).trans B))

theorem period_iff_edges (hm:1<m) (hr:0<r):
    Period m h r ↔ ∀n q,Edge m h n q → n.factorization q<r.factorization q:=by
  refine ⟨fun H n q E=>H.cross hm E.1 E.2.1 E.2.2.1 E.2.2.2,fun H=>⟨hr,fun n hn=>?_⟩⟩
  have K:=Nat.add_pos_left hn r
  exact ⟨fun A=>edges_descend hm hr H K A
      (by rw [Nat.gcd_add_self_left];exact Nat.gcd_dvd_left _ _),
    fun A=>edges_descend hm hr H hn A (Nat.dvd_add
      (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))⟩

end Torus.Cutoff
