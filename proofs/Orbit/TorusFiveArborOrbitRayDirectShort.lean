import TorusFiveArborOrbitRayReserve
namespace Torus.Near
open Finset Tall Trit
open scoped Classical
variable {a b d t p m n N u v r s:ℕ} {I J:Type} [Fintype I] {f:I→Point} {w:I→Fin t}

theorem direct_short [NeZero m] (hp:p.Prime) (hn:0<n) (wide:Separated m p d)
    (co:Nat.Coprime (m*n) (p*p))
    (big:m*(p+1)≤tau (m*p) (n*p)+d)
    (small:n<p+1) (Dm:2≤m):tau (m*p) (n*p)+n<p+1+m*n:=by
  let _ : Fact p.Prime:=⟨hp⟩
  obtain ⟨f,cap⟩ := tau_spec (Nat.mul_pos (NeZero.pos m) hp.pos) (Nat.mul_pos hn hp.pos)
  have :=wide.1
  have h : Multi m n p d f := ⟨co,by omega,cap,by rw [Fintype.card_fin];exact big,by omega⟩
  obtain ⟨w,Y,W⟩:=h.direct_rainbow hn wide
  let _ : NeZero n:=⟨hn.ne'⟩
  simpa only [Fintype.card_fin] using W.short Y small Dm

theorem separated_two (Y:129*d+257≤p):Separated 2 p d:=by
  refine ⟨Y,fun q Q D=>?_⟩
  have E:=(Nat.prime_dvd_prime_iff_eq Q Nat.prime_two).mp D
  subst q
  rw [Nat.Prime.factorization_self Nat.prime_two,pow_one]
  exact ⟨Y,Or.inl (by omega)⟩

theorem twin_exact (P:p.Prime) (V:2^a<p+1) (Y:129*(p+1-2^a)+257≤p):
    tau (2*p) (2^a*p)=p+2^a:=by
  apply le_antisymm _ (Twin.prime_lower P (by omega) V.le)
  by_contra! L
  have E:Nat.Coprime 2 p:=(Nat.coprime_primes Nat.prime_two P).mpr (by omega)
  have C:=E.mul_left (E.pow_left a)
  have B:=direct_short P (by positivity:0<2^a) (separated_two Y) (C.mul_right C) (by omega) V (by decide)
  omega

theorem near32822 :tau 32822 268877824=32795:=by
  have H:=twin_exact (a:=14) Duplex.Partial.prime16411 (by decide) (by decide)
  exact H

end Torus.Near
