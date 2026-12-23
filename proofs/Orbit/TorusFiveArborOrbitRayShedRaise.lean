import TorusFiveArborOrbitRayShedStage
namespace Torus.Duplex.Ridge.Peel
open Digits Ovals Finset Extension Near Tall Palette Torus.High
variable {a b d m n k p q t j r l:ℕ}
variable {x y h g z K M N:ℕ}


theorem power_binary (Q:q.Prime) (O:17≤q) (P:p.Prime) (H:12*q+4≤p):
    Nat.clog 2 (targetBit q p)≤(exactFormula (2*q*p)).factorization 2:=by
  apply (Nat.clog_le_iff_le_pow Nat.prime_two.one_lt).mpr
  exact le_of_not_gt (fun h=>lt_irrefl _ (binary_at Q O P H h))

theorem raises (Q:q.Prime) (O:17≤q) (P:p.Prime) (H:12*q+4≤p)
    (V:2^(Nat.clog 2 (p+1))<targetBit q p):
    p^2*(2^Nat.clog 2 (targetBit q p)*q^(Nat.clog q (p+1)+2))∣exactFormula (2*q*p):=by
  have hm:1<2*q*p:=one_lt_mul_of_lt_of_le (by omega) P.one_lt.le
  have M:=(formula_period _ hm).1.1.1
  have W:=(Nat.prime_two.pow_dvd_iff_le_factorization M.ne').mpr (power_binary Q O P H)
  have R:=(Q.pow_dvd_iff_le_factorization M.ne').mpr (odd_at Q O P H V)
  have Y:p^2∣exactFormula (2*q*p):=(dvd_mul_right _ _).trans
    (sandwich (m:=2*q) (by omega) P (by omega) (family Q (by omega) H)).1
  have c := Nat.coprime_of_lt_prime (n:=2*q) (by omega) (by omega) P
  have d := (Nat.coprime_primes Nat.prime_two Q).mpr (by omega)
  apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ Y (((d.pow_left _).pow_right _).mul_dvd_of_dvd_of_dvd W R)
  exact ((((c.of_dvd_right (dvd_mul_right 2 q)).pow_right _).mul_right
    ((c.of_dvd_right (dvd_mul_left q 2)).pow_right _))).pow_left _

theorem upper_or_exception (Q:q.Prime) (O:17≤q) (P:p.Prime) (H:12*q+4≤p):
    (exactFormula (2*q*p)).factorization q=Nat.clog q (2*(p+1))+1 ∨
    ((exactFormula (2*q*p)).factorization q=Nat.clog q (p+1)+1 ∧
      Nat.clog q (2*(p+1))=Nat.clog q (p+1)+1 ∧
      q^Nat.clog q (p+1)<2*(p+1) ∧
      targetBit q p≤2^Nat.clog 2 (p+1) ∧
      q*(2*(p+1)-q^Nat.clog q (p+1))+
        (2*(q^Nat.clog q (p+1)-(p+1))+(q-2))/(q-1)<3*(p+1)):=by
  rcases Palette.upper_or_exception Q O P H with Y|⟨Y,C,D,_⟩
  · exact Or.inl Y
  have V:targetBit q p≤2^Nat.clog 2 (p+1):=le_of_not_gt (fun h=>by
    have :=odd_at Q O P H h;omega)
  refine Or.inr ⟨Y,C,D,V,?_⟩
  have T:=rounded_two P.pos
  have G:=Nat.le_pow_clog Q.one_lt (p+1)
  have J:=Nat.mul_le_mul_left q G
  have W:=Nat.mul_le_mul_left q D.le
  rw [mul_left_comm q 2] at W
  unfold targetBit effective at V
  rw [add_mul,one_mul,Nat.mul_sub q] at V
  rw [Nat.mul_sub,mul_left_comm q 2]
  omega

end Torus.Duplex.Ridge.Peel
