import TorusFiveArborOrbitRayPairDisc

namespace Torus.OrbitRay.Jet
open Finset Polynomial
open scoped Classical
noncomputable section

variable {K:Type} [Field K] {F G H:Plane K} {u v w:Power} {m n d e:ℕ}

variable {I:Type} {t z:I→K} {i j k:I} {p:ℕ}

variable {a b c l r f s u:K}

theorem disc_lift {h:K} (B:(2:K)≠0) (T:(3:K)≠0)
    (Q:∀w:K,w≠0→disc a b c l r f h w=0) (w:Plane K):
    disc (MvPolynomial.C a) (MvPolynomial.C b) (MvPolynomial.C c) (MvPolynomial.C l)
      (MvPolynomial.C r) (MvPolynomial.C f) (MvPolynomial.C h) w=0:=by
  let C₁:K→+* Plane K:=MvPolynomial.C
  have E (u:K) (U:u≠0):disc (C₁ a) (C₁ b) (C₁ c) (C₁ l) (C₁ r) (C₁ f)
      (C₁ h) (C₁ u)=0:=by
    have L:=congrArg C₁ (Q u U)
    simp only [disc,map_add,map_mul,map_sub,map_pow,map_ofNat,map_zero] at L
    exact L
  have U:=E 1 one_ne_zero
  have V:=E (-1) (neg_ne_zero.mpr one_ne_zero)
  have W:=E 2 B
  simp only [map_one,map_neg,map_ofNat,disc] at U V W
  have J:(6:Plane K)≠0:=by
    have R:(6:K)≠0:=by rw [show (6:K)=2*3 by ring];exact mul_ne_zero B T
    rw [←show C₁ 6=6 by rw [map_ofNat]]
    exact ((isUnit_iff_ne_zero.mpr R).map C₁).ne_zero
  apply mul_left_cancel₀ J
  rw [mul_zero]
  change 6*disc (C₁ a) (C₁ b) (C₁ c) (C₁ l) (C₁ r) (C₁ f) (C₁ h) w=0
  unfold disc
  linear_combination -3*(w+1)*(w-2)*U+(w-1)*(w-2)*V+2*(w-1)*(w+1)*W

theorem no_constant_square (P:Prime G) {c:K} (V:c≠0) (Y:MvPolynomial.C c*G=F^2):False:=by
  obtain ⟨R,E⟩:=P.dvd_of_dvd_pow (show G∣F^2 by rw [←Y]; exact dvd_mul_left ..)
  have D:G∣MvPolynomial.C c:=by
    refine ⟨R^2,?_⟩
    apply mul_right_cancel₀ P.ne_zero
    rw [Y,E];ring
  have B:=deg_dvd (show (MvPolynomial.C c:Plane K)≠0 from
    (isUnit_iff_ne_zero.mpr V).map MvPolynomial.C |>.ne_zero) D
  rw [MvPolynomial.totalDegree_C] at B
  exact (prime_deg P).not_ge B

theorem disc_nonzero {h:K} (B:(2:K)≠0) (T:(3:K)≠0)
    (P:Prime (curve a b c l r f)) (V:a-b*h+c*h^2≠0):
    ∃w:K,w≠0 ∧ disc a b c l r f h w≠0:=by
  by_contra! L
  let C₁:K→+* Plane K:=MvPolynomial.C
  have J:=parallel (C₁ a) (C₁ b) (C₁ c) (C₁ l) (C₁ r) (C₁ f)
    (C₁ h) (MvPolynomial.X false) (MvPolynomial.X true)
  rw [disc_lift B T L,sub_zero] at J
  have W:(4:K)≠0:=by rw [show (4:K)=2*2 by ring];exact mul_ne_zero B B
  have E:4*(C₁ a-C₁ b*C₁ h+C₁ c*C₁ h^2)=C₁ (4*(a-b*h+c*h^2)):=by
    simp only [map_mul,map_add,map_sub,map_pow,map_ofNat]
  rw [E] at J
  exact no_constant_square P (mul_ne_zero W V) J

end
end Torus.OrbitRay.Jet
