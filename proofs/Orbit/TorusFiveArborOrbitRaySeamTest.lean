import TorusFiveArborOrbitRaySeamLower
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}

variable {u v w s x y z:ℕ}

open Torus.High
variable {D A K B N:ℕ}


theorem SeamData.selection (F:SeamData q p a b):
    exactFormula (2*q*p)=ceiling q p a b ↔ Labels (2*q) (2^(a+1)*q^(b+1)) (p+1):=by
  rw [←F.test]
  have C:=F.big
  have E:=F.large
  have G:=F.prime.pos
  have J:(ceiling q p a b).factorization 2=a+1:=by
    rw [ceiling,mul_comm (p^2),ArcHeight.val_away F.prime Nat.prime_two (by omega) (by positivity),
      ArcHeight.val_away F.qprime Nat.prime_two (by omega) (by positivity),
      Nat.factorization_pow_self Nat.prime_two]
  constructor
  · intro H;rw [H,J]
  intro H
  rcases F.bounds with K|K
  · exact K
  rw [K,Nat.factorization_mul (by decide) (by unfold ceiling;positivity),add_apply,J,
    Nat.Prime.factorization_self Nat.prime_two] at H
  omega

theorem SeamData.exact_test (F:SeamData q p a b):
    exactFormula (2*q*p)=if Labels (2*q) (2^(a+1)*q^(b+1)) (p+1)
      then ceiling q p a b else 2*ceiling q p a b:=by
  split_ifs with h
  · exact F.selection.mpr h
  exact F.bounds.resolve_left (mt F.selection.mp h)

theorem SeamData.must (F:SeamData q p a b) (H:exactFormula (2*q*p)=ceiling q p a b):
    q*(p+1)≤2^(a+1)+(q-1)*(q^b-(p+1)+4*scraps q b (p+1)):=by
  have :=F.prime.two_le
  exact scraps_necessary F.qprime F.big (by omega) (F.selection.mp H)

theorem SeamData.cannot (F:SeamData q p a b)
    (H:2^(a+1)+(q-1)*(q^b-(p+1)+4*scraps q b (p+1))<q*(p+1)):
    exactFormula (2*q*p)=2*ceiling q p a b:=
  F.bounds.resolve_left (mt F.must H.not_ge)

end Torus.Duplex.Ridge.Palette
