import TorusFiveArborOrbitRayDirectRainbow
namespace Torus.Near.Trit
open Finset Tall
open scoped Classical
variable {b t p N k u v d n : ℕ} {I J : Type}

theorem separated_three (Y:129*d+257≤p):Separated 3 p d:=by
  refine ⟨Y,fun q Q D=>?_⟩
  have E:=(Nat.prime_dvd_prime_iff_eq Q Nat.prime_three).mp D
  subst q
  rw [Nat.Prime.factorization_self Nat.prime_three,pow_one]
  exact ⟨Y,Or.inl (by omega)⟩

theorem direct_upper (P:p.Prime) (Y:129*d+257≤p)
    (M:3*(p+1)≤tau (3*p) (3^(b+1)*p)+d):
    tau (3*p) (3^(b+1)*p)≤limit b (p+1):=by
  let _ : Fact p.Prime:=⟨P⟩
  have C:Nat.Coprime 3 p:=(Nat.coprime_primes Nat.prime_three P).mpr (by omega)
  have B:0<3^(b+1):=Nat.pow_pos Nat.prime_three.pos
  obtain ⟨f,K₁⟩:=tau_spec (show 0<3*p by omega) (Nat.mul_pos B P.pos)
  have L:=C.mul_left (C.pow_left (b+1))
  have H:Multi 3 (3^(b+1)) p d f:=⟨L.mul_right L,by omega,K₁,
    by rw [Fintype.card_fin];exact M,by omega⟩
  obtain ⟨w,J,Q⟩:=H.direct_rainbow B (separated_three Y)
  apply Form.ceiling
  exact ⟨f,w,⟨fun i _ j _=>J i j,fun i _ j _ l _ A U V E W=>(Q i j l A U V W).1 E⟩⟩

theorem direct_exact (P:p.Prime) (Y:129*d+257≤p)
    (T:10*(p+1)≤10*3^b+7*(d+1)):
    tau (3*p) (3^(b+1)*p)=limit b (p+1):=by
  apply le_antisymm _ (prime_lower P (by omega) (by omega))
  by_contra! L
  have M:3*(p+1)≤tau (3*p) (3^(b+1)*p)+d:=by unfold limit at L;omega
  exact L.not_ge (direct_upper P Y M)


theorem direct_edge (P:p.Prime) (Y:129*prior b p+257≤p):
    tau (3*p) (3^(b+1)*p)=min (3*(p+1)) ((11*(p+1)+10*3^b)/7):=by
  apply direct_exact P Y
  unfold prior limit;omega

end Torus.Near.Trit
