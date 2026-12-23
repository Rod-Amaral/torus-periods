import TorusFiveArborOrbitRayPatch

namespace Torus.OrbitRay.Jet
open Finset Polynomial
open scoped Classical
noncomputable section

variable {K:Type} [Field K] {F G H:Plane K} {u v w:Power} {m n d e:ℕ}

variable {I:Type} [Fintype I] {t z:I→K} {i j k:I} {p:ℕ}

variable [Fintype K]

theorem Envelope.flip (A:Envelope t z d F) (B:(2:K)≠0)
    (J:F=G*H^2) (D:G.totalDegree=0) (E:i≠j):
    fence t z i*traceOn t z j H= -(fence t z j*traceOn t z i H):=by
  have P:(fence t z i*traceOn t z j H)^2=(fence t z j*traceOn t z i H)^2:=by
    rw [mul_pow,mul_pow,←A.along,←A.along,J,MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp D]
    simp only [map_mul,map_pow,traceOn_C]
    ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp P with V|V
  · have R:=congrArg (eval (slope t z i j)) V
    simp only [eval_mul] at R
    rw [traceOn_eval,traceOn_eval,A.cloud.coincide E,show (fence t z j).eval (slope t z i j)= -(fence t z i).eval (slope t z i j)
      from by rw [A.cloud.fence_flip E,neg_neg]] at R
    have X₀:=A.cloud.fence_pass E
    have Y:MvPolynomial.eval (linePt t z j (slope t z i j)) H≠0:=by
      intro L
      have W:=pow_ne_zero 2 X₀
      apply W
      rw [←eval_pow,←A.along,traceOn_eval,A.cloud.coincide E,J,map_mul,map_pow,L]
      ring
    exfalso
    apply mul_ne_zero B (mul_ne_zero X₀ Y)
    linear_combination R
  exact V

theorem Envelope.nonsquare (A:Envelope t z d F) (B:(2:K)≠0)
    (L:2<Fintype.card I) (J:F=G*H^2):G.totalDegree≠0:=by
  intro D
  obtain ⟨i,j,k,_,_,_,E,V,W⟩:=two_lt_card_iff.mp
    (show 2<(univ:Finset I).card from by rwa [card_univ])
  have U (i:I):traceOn t z i H≠0:=by
    intro h
    apply A.along_ne i
    rw [J,map_mul,map_pow,h];ring
  have B₁:(2:K[X])≠0:=by simpa only [map_ofNat] using (C_ne_zero.mpr B)
  apply mul_ne_zero B₁ (mul_ne_zero (A.cloud.fence_nonzero i)
    (mul_ne_zero (U j) (U k)))
  linear_combination (traceOn t z k H)*(A.flip B J D E)+
    (traceOn t z j H)*(A.flip B J D V)-(traceOn t z i H)*(A.flip B J D W)

end
end Torus.OrbitRay.Jet
