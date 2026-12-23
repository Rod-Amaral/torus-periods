import TorusFiveArborOrbitRayShedAll
namespace Torus.Duplex.Ridge.Peel
open Digits Ovals Finset Extension Near Tall Palette Torus.High
variable {a b d m n k p q t j r l:ℕ}
variable {x y h g z K M N:ℕ}


def blocked (q t K B:ℕ):Prop:=
    (q-1)*(K+(q+1)*(B-t))<(q-1)*(q*t)+2*(B-t)

theorem necessary (Q:q.Prime) (big:17≤q) (T:3≤t)
    (L:Labels (2*q) (2^a*q^(b+1)) t):
    (q-1)*(q*t)+2*(q^b-t)≤(q-1)*(2^a+(q+1)*(q^b-t)):=by
  let _ : Fact q.Prime:=⟨Q⟩
  have C:=(Nat.coprime_primes Nat.prime_two Q).mpr (by omega)
  obtain ⟨F⟩:=from_labels C T L
  cases b with
  | zero=>
    have H:=Weighted.bound F big
    simpa only [pow_zero,Nat.sub_eq_zero_of_le (by omega:1≤t),mul_zero,add_zero] using
      Nat.mul_le_mul_left (q-1) H
  | succ b=>exact total F big

theorem must (D:SeamData q p a b) (H:exactFormula (2*q*p)=Palette.ceiling q p a b):
    ¬blocked q (p+1) (2^(a+1)) (q^b):=by
  have :=D.prime.two_le
  exact not_lt_of_ge (necessary D.qprime D.big (by omega) (D.selection.mp H))

theorem cannot (D:SeamData q p a b)
    (H:blocked q (p+1) (2^(a+1)) (q^b)):
    exactFormula (2*q*p)=p^2*(2^(a+2)*q^(b+2)):=by
  rw [D.bounds.resolve_left (fun E=>must D E H),Palette.ceiling]
  ring

end Torus.Duplex.Ridge.Peel
