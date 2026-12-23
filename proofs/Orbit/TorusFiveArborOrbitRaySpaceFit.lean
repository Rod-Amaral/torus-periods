import TorusFiveArborOrbitRayLinearConic


namespace Torus.Near
open ArcGap Finset Tall Average TangentProof
open scoped Classical
variable {p q k d m n r s : ℕ} [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "P" => ZMod p
variable {S:Finset (XY p)}

omit [Fact p.Prime] in
theorem linear_fit (e:ℕ) (D:129*e+257≤p):CanEnclose p e:=by
  intro inst A H E B
  exact OrbitRay.linear_enclose H E (d:=p+2-A.card) (by omega) (by omega)

omit [Fact p.Prime] in
theorem space_bound (M₀:2≤m) (W:Space m p d):126*d+196≤p:=by
  obtain ⟨q,Q,V⟩:=Nat.exists_prime_and_dvd (show m≠1 by omega)
  have J:0<m.factorization q:=Q.factorization_pos_of_dvd (by omega) V
  have E:=W q Q V 0 J
  rw [budget] at E
  let k:=q^m.factorization q
  have B:2≤k:=Q.two_le.trans (Nat.le_self_pow (by omega) _)
  have Y:=Nat.mul_le_mul_right (loss d) B
  have U:=Nat.mul_le_mul_right (2*(k*loss d)+4) B
  change k*loss d+2*(k*(2*(k*loss d)+4))<p+1 at E
  unfold loss at *
  omega

omit [Fact p.Prime] in
theorem space_fit (M₀:2≤m) (W:Space m p d):Fits m p d:=by
  by_cases L:d<2*m
  · exact Or.inl L
  have B:=space_bound M₀ W
  have E:d/m≤d/2:=Nat.div_le_div_left M₀ (by decide:0<2)
  exact Or.inr (linear_fit _ (by omega))

open Ovals
omit [Fact p.Prime] in
theorem space_labels (M₀:2≤m) (hp:p.Prime) (hn:0<n)
    (wide:Space m p d) (co:Nat.Coprime (m*n) (p*p))
    (big:m*(p+1)≤tau (m*p) (n*p)+d):Labels m n (p+1-d):=by
  let _ : NeZero m:=⟨by omega⟩
  have B:=space_bound M₀ wide
  exact fit_general_labels hp hn wide co (by omega) (space_fit M₀ wide) (by omega) big
end Torus.Near
