import TorusFiveArborOrbitRayCutProject
namespace Torus.ArcHeight
open Finset Cutoff Indicator
variable {a b d m n k p q t j r l h s u v T:ℕ}


theorem low_collision (Q:q.Prime) (ha:0<a) (hr:0<r) (C:r.Coprime q) (hn:0<n)
    (F:tau (q^a) (q^b)=2*q^a) (L:tau r n≤q^(k+1)) (D:b+k≤n.factorization q):
    tau (r*q^a) n=q^a*tau r n:=by
  let _ : Fact q.Prime:=⟨Q⟩
  let s:=ordCompl[q] n
  have G:=Nat.ordCompl_pos q hn.ne'
  have V:=C.mul_left (Nat.coprime_ordCompl Q hn.ne').symm
  have E:s*ordProj[q] n=n:=Nat.div_mul_cancel (Nat.ordProj_dvd n q)
  have X:=strip _ _ _ hr G (Nat.ordProj_pos n q) (V.pow_right _)
  rw [E] at X
  rw [X] at L
  have B:=Transfer.product r s a b k ha hr G V L F
  have K:=(Nat.one_lt_pow ha.ne' Q.one_lt).trans_le (Nat.le_mul_of_pos_left _ hr)
  have M:s*q^(b+k)∣n:=by rw [←E];exact Nat.mul_dvd_mul_left _ (pow_dvd_pow _ D)
  refine le_antisymm (projection Q hr hn _) ?_
  rw [X,←B]
  exact mono_height K (Nat.mul_pos G (Nat.pow_pos Q.pos)) M

theorem top_collision (Q:q.Prime) (ha:0<a) (hr:0<r) (C:r.Coprime q) (hn:0<n)
    (H:Period (r*q^a) (2*(r*q^a)) T)
    (L:tau r n≤q ∨ tau r n=2*r) (D:T.factorization q≤n.factorization q):
    Saturated (r*q^a) n:=by
  refine ⟨q,a,r,Q,ha,hr,C,rfl,?_⟩
  rcases L with A|A
  · exact low_collision (k:=0) Q ha hr C hn (top_floor Q ha hr H) (by rwa [pow_one]) D
  apply restore_all Q ha hr C hn _ D
  rwa [A,show q^a*(2*r)=2*(r*q^a) by ring]

theorem top_two (Q:q.Prime) (A:0<a) (R:0<r) (C:r.Coprime q) (N:0<n)
    (H:Period (r*q^a) (2*(r*q^a)) T)
    (L:tau r n≤q ∨ tau r n=2*r) (F:¬Saturated (r*q^a) n):
    n.factorization q<T.factorization q:=
  lt_of_not_ge (fun D=>F (top_collision Q A R C N H L D))

end Torus.ArcHeight
