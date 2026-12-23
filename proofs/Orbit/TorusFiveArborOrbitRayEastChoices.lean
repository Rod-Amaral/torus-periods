import TorusFiveArborOrbitRayEast
namespace Torus.Duplex.Partial
open Digits Ovals Finset Near
variable {p a b k t n d L:ℕ}

theorem east_choices (P:p.Prime) (D:2^a≤p+1) (Y:129*west_loss a p+257≤p)
    (T:2^a+2*3^mid p<4*(p+1-west_loss a p) ∨
       9*2^a+13*3^mid p<30*(p+1-west_loss a p))
    (W:3*(p+1)≤2*2^lo p):
    exactFormula (6*p)=baseHeight p*3*p^2 ∨ exactFormula (6*p)=baseHeight p*6*p^2:=by
  obtain ⟨r,H⟩:=east_min P (by omega) (beyond_three_exact P D Y T)
  have V:=east_ceiling P (by omega) W
  rw [H,show baseHeight p*6*p^2=baseHeight p*3*p^2*2 by ring] at V
  have E:0<baseHeight p*3*p^2:=by have :=P.pos;unfold baseHeight;positivity
  rcases Nat.dvd_prime Nat.prime_two |>.mp ((Nat.mul_dvd_mul_iff_left E).mp V) with rfl|rfl
  · exact Or.inl (by rw [H,mul_one])
  exact Or.inr (by rw [H];ring)

theorem east_exponent (P:p.Prime) (D:2^a≤p+1) (Y:129*west_loss a p+257≤p)
    (T:2^a+2*3^mid p<4*(p+1-west_loss a p) ∨
       9*2^a+13*3^mid p<30*(p+1-west_loss a p))
    (W:3*(p+1)≤2*2^lo p):
    (exactFormula (6*p)).factorization 3=mid p+2:=by
  have B:((baseHeight p*3*p^2)).factorization 3=mid p+2:=by
    have E:0<p:=P.pos
    have X:¬3∣p:=fun e=>by have :=(Nat.prime_dvd_prime_iff_eq Nat.prime_three P).mp e;omega
    rw [baseHeight,Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity)]
    simp [Nat.factorization_pow, Nat.factorization_eq_zero_of_not_dvd X,
      Nat.factorization_eq_zero_of_not_dvd (by decide:¬3∣2),
      Nat.prime_three.factorization_self]
  rcases east_choices P D Y T W with G|G
  · rwa [G]
  rw [G,show baseHeight p*6*p^2=baseHeight p*3*p^2*2 by ring,
    Nat.factorization_mul (by have :=P.pos;unfold baseHeight;positivity) (by decide),
    add_apply,B,Nat.factorization_eq_zero_of_not_dvd (by decide:¬3∣2),add_zero]

end Torus.Duplex.Partial
