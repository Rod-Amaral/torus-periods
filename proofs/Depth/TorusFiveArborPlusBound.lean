import TorusFiveArborPlusAll
namespace Torus.Duplex
open Digits Ovals Finset Ridge Near
variable {p a b k t n d : ℕ}

theorem six_safe (hp:p.Prime) (big:3<p) (a b:ℕ) :
    Nat.Coprime (6*(2^a*3^b)) (p*p) := by
  have E:Nat.Coprime 2 p:=(Nat.coprime_primes (by decide) hp).mpr (by omega)
  have F:Nat.Coprime 3 p:=(Nat.coprime_primes (by decide) hp).mpr (by omega)
  have H:Nat.Coprime (6*(2^a*3^b)) p:=(E.mul_left F).mul_left ((E.pow_left _).mul_left (F.pow_left _))
  exact H.mul_right H

theorem six_room (d:ℕ) (large:37*(7*d+10)+24≤p) : Room 6 p d := by
  intro q Q H
  have y:=Nat.le_of_dvd (by decide : 0<6) H
  have U:q=2 ∨ q=3:=by
    rcases (Q.dvd_mul.mp (show q∣2*3 from H)) with w|w
    · exact Or.inl (Nat.prime_dvd_prime_iff_eq Q (by decide) |>.mp w)
    exact Or.inr (Nat.prime_dvd_prime_iff_eq Q (by decide) |>.mp w)
  unfold Wide Near.loss
  rcases U with rfl|rfl <;> constructor <;> omega

theorem six_partial (hp:p.Prime) (large:37*(7*d+10)+24≤p) (few:d<12)
    (many:6*(p+1)≤tau (6*p) (2^a*3^(b+1)*p)+d):
    4*(p+1-d)≤2^a+2*3^b ∧ 30*(p+1-d)≤9*2^a+13*3^b:=by
  have h:=squarefree_labels hp (by positivity:0<2^a*3^(b+1)) (show Squarefree 6 from (Nat.squarefree_mul (by decide:Nat.Coprime 2 3)).mpr ⟨Nat.prime_two.squarefree,Nat.prime_three.squarefree⟩)
    (six_room d large) (six_safe hp (by omega) _ _) (by omega) few (by omega) many
  obtain ⟨F⟩:=Fair.from_labels (by omega) h
  let G:Board 3 a b (p+1-d):=⟨F.h,F.ok⟩
  exact ⟨G.mosaic_all (by omega),G.lock_all (by omega)⟩
end Torus.Duplex
