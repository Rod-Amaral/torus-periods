import TorusFiveArborOrbitRaySign

namespace Torus.OrbitRay.Jet
open Finset Polynomial
open scoped Classical
noncomputable section

variable {K:Type} [Field K] {F G H:Plane K} {u v w:Power} {m n d e:ℕ}

variable {I:Type} [Fintype I] {t z:I→K} {i j k:I} {p:ℕ}

variable [Fintype K]

omit [Fintype K] in
theorem prime_deg (P:Prime G):0<G.totalDegree:=by
  by_contra! h
  have E:=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
  have V:G.coeff 0≠0:=by
    intro W
    rw [W,map_zero] at E
    exact P.ne_zero E
  apply P.not_isUnit
  rw [E]
  exact (isUnit_iff_ne_zero.mpr V).map MvPolynomial.C

theorem Envelope.single (A:Envelope t z d F) (B:(2:K)≠0)
    (L:2<Fintype.card I):
    ∃G H R:Plane K,Prime G ∧ ¬G∣H ∧ F=G*H*R^2:=by
  obtain ⟨i⟩:=Fintype.card_pos_iff.mp (show 0<Fintype.card I by omega)
  have E:F≠0:=fun e=>A.along_ne i (by rw [e,map_zero])
  have W:∃e:ℕ,∃G R:Plane K,F=G*R^2 ∧ G.totalDegree=e:=⟨_,F,1,by simp,rfl⟩
  obtain ⟨M,R,V,D⟩:=Nat.find_spec W
  have M₀:=left_ne_zero_of_mul (ne_of_eq_of_ne V.symm E)
  have J:¬IsUnit M:=by
    intro j
    have :=deg_dvd (one_ne_zero: (1:Plane K)≠0) (j.dvd)
    rw [MvPolynomial.totalDegree_one] at this
    exact A.nonsquare B L V (Nat.eq_zero_of_le_zero this)
  obtain ⟨G,Q,H,rfl⟩:=WfDvdMonoid.exists_irreducible_factor J M₀
  have P:=UniqueFactorizationMonoid.irreducible_iff_prime.mp Q
  refine ⟨G,H,R,P,?_,V⟩
  rintro ⟨U,rfl⟩
  have N:Nat.find W≤U.totalDegree:=Nat.find_min' W ⟨U,G*R,by rw [V];ring,rfl⟩
  have Z:=right_ne_zero_of_mul M₀
  rw [deg_mul P.ne_zero Z,deg_mul P.ne_zero (right_ne_zero_of_mul Z)] at D
  have :=prime_deg P
  omega

end
end Torus.OrbitRay.Jet
