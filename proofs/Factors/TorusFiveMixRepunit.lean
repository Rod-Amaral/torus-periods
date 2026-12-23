import TorusFiveMixExact
namespace Torus.Mix
variable {q a p r s b k i c j u v:ℕ}

theorem third (hp:p.Prime) (big:41≤p) (ha:0<a)
    (large:4*3^a<p) (edge:2*p+1=3^(k+1)) (room:p+3^a≤2^(Nat.clog 2 (p+1))) :
    (exactFormula (2*3^a*p)).factorization 3 =
      (exactFormula (3^a)).factorization 3+k := by
  have b : 2^1=2 := by decide
  rw [←b]
  have qr := (Nat.coprime_primes hp (show Nat.Prime 3 by decide)).mpr (by omega)
  apply one_less (a:=a) (r:=2) (c:=1) (by decide) ha hp Nat.prime_two (by decide)
    ((by decide : Nat.Coprime (2^1) 3).mul_left qr)
    (by rw [b];exact (Nat.coprime_primes Nat.prime_two hp).mpr (by omega))
    (by rw [b,←mul_assoc];exact large)
    (Or.inr (by omega)) (Or.inr (by omega)) (by rw [b];omega) room
  rw [pow_succ] at edge
  omega

theorem repunit_gap (big:41≤p) (edge:2*p+1=3^(k+1)) :
    p+3≤2^(Nat.clog 2 (p+1)) := by
  have high := Nat.le_pow_clog (by decide:1<2) (p+1)
  have e : 3≤Nat.clog 2 (p+1) := by
    by_contra! no
    have := Nat.pow_le_pow_right (by decide:0<2) (show Nat.clog 2 (p+1)≤2 by omega)
    omega
  have d := pow_dvd_pow 2 e
  have mod8 : ∀ n:ℕ, 3^n%8=1 ∨ 3^n%8=3 := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [pow_succ,Nat.mul_mod]
      rcases ih with H|H <;> rw [H] <;> decide
  have := mod8 (k+1)
  omega

theorem repunit (hp:p.Prime) (big:41≤p) (edge:2*p+1=3^(k+1)) :
    (exactFormula (6*p)).factorization 3 = k+2 := by
  have b := third (a:=1) hp big (by decide) (by omega) edge (repunit_gap big edge)
  have h : Nat.Prime 3 := by decide
  rw [pow_one,formula_odd_prime 3 h (by decide),Nat.factorization_pow_self h,add_comm] at b
  exact b

#print axioms third
#print axioms repunit
end Torus.Mix
