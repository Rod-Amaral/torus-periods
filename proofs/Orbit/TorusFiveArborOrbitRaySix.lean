import TorusFiveArborOrbitRayTrit
namespace Torus.Duplex
open Digits Ovals Finset Ridge Near
variable {p a b k t n d : ℕ}

theorem six_space (d:ℕ) (large:273*d+414≤p):Space 6 p d:=by
  intro q Q H
  have U:q=2 ∨ q=3:=by
    rcases (Q.dvd_mul.mp (show q∣2*3 from H)) with w|w
    · exact Or.inl (Nat.prime_dvd_prime_iff_eq Q (by decide) |>.mp w)
    exact Or.inr (Nat.prime_dvd_prime_iff_eq Q (by decide) |>.mp w)
  rcases U with rfl|rfl
  · rw [Extension.six_binary,pow_one]
    intro i I
    have X:i=0:=by omega
    subst i
    rw [Near.budget]
    unfold Near.loss
    omega
  rw [Extension.six_ternary,pow_one]
  intro i I
  have X:i=0:=by omega
  subst i
  rw [Near.budget]
  unfold Near.loss
  omega

theorem six_cover (hp:p.Prime) (large:273*d+414≤p) (few:ArcRoom 6 p d)
    (many:6*(p+1)≤tau (6*p) (2^a*3^(b+1)*p)+d):
    4*(p+1-d)≤2^a+2*3^b ∧ 30*(p+1-d)≤9*2^a+13*3^b:=by
  have h:=cover_general_labels hp (by positivity:0<2^a*3^(b+1)) (six_space d large)
    (six_safe hp (by omega) _ _) (by omega) few (by omega) many
  obtain ⟨F⟩:=Fair.from_labels (by omega) h
  let G:Board 3 a b (p+1-d):=⟨F.h,F.ok⟩
  exact ⟨G.mosaic_all (by omega),G.lock_all (by omega)⟩
end Torus.Duplex
