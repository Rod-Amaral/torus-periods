import TorusFiveArborOrbitRaySeam
namespace Torus.Duplex.Ridge
open Digits Ovals Finset
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z N:ℕ}
variable {F:Board q a b t} {T:Finset (Fin t)} {X:ZMod 2}


def scraps (q b t:ℕ):=(q^b-t)/(q-2)

theorem Board.solid_lower [Fact q.Prime] (F:Board q a b t) (odd:2<q) (X:ZMod 2):
    t≤(F.ports X).card+2*scraps q b t:=by
  have H:F.holds X univ (q^0):=by intro i _ u j _ v;simp [Int.ModEq]
  obtain ⟨z,U,V⟩:=integer_loss odd H b (by omega)
  rw [card_univ,Fintype.card_fin] at U V
  have W:z≤scraps q b t:=by
    apply (Nat.le_div_iff_mul_le (by omega:0<q-2)).mpr
    rw [mul_comm];omega
  rw [F.port_size odd]
  omega

theorem Board.scrap_bound [Fact q.Prime] (F:Board q a b t) (big:17≤q):
    q*t≤2^a+(q-1)*(q^b-t+4*scraps q b t):=by
  have h:=F.solid_lower (by omega) 0
  have g:=F.solid_lower (by omega) 1
  have u:=card_union_add_card_inter (F.ports 0) (F.ports 1)
  have m:=card_le_univ (F.ports 0 ∪ F.ports 1)
  rw [ZMod.card] at m
  have O:=F.billed (by omega) (by decide:(0:ZMod 2)≠1) (Palette.rate F big)
  have D:t≤(F.ports 0 ∩ F.ports 1).card+(q^b-t+4*scraps q b t):=by omega
  have K:=Nat.mul_le_mul_left (q-1) D
  rw [mul_add,Nat.sub_mul q 1 t,one_mul] at K
  omega

theorem scraps_necessary (Q:q.Prime) (big:17≤q) (T:3≤t)
    (L:Labels (2*q) (2^a*q^(b+1)) t):
    q*t≤2^a+(q-1)*(q^b-t+4*scraps q b t):=by
  let _ : Fact q.Prime:=⟨Q⟩
  have C:=(Nat.coprime_primes Nat.prime_two Q).mpr (by omega)
  obtain ⟨F⟩:=from_labels C T L
  exact F.scrap_bound big

end Torus.Duplex.Ridge
