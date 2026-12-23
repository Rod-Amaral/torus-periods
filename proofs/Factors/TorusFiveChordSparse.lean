import TorusFiveChordLower
namespace Torus.Chord
open Polynomial Finset
open scoped Classical
variable {p a b k t n m : ℕ} [Fact p.Prime]
noncomputable section
local notation "F" => ZMod p
local notation "P" => Polynomial (ZMod p)

variable {S:Finset (ZMod p)} {Q:ZMod p→Polynomial (ZMod p)} {u d:ℕ}

theorem Family.estimate (h:Family S Q) (odd:2*m+1=p) (hu:1≤u) (size:41*u^2≤p)
    (big:4≤S.card) :
    u*S.card^2 ≤ 20*p*S.card+8*u*p := by
  have b:=h.lower odd (by nlinarith) big
  have c:=h.upper odd hu size
  zify at big ⊢
  apply le_of_mul_le_mul_left _ (by omega:0<(S.card:ℤ))
  nlinarith only [mul_le_mul_of_nonneg_left b (Int.natCast_nonneg u),c]

theorem Family.sparse (h:Family S Q) (hd:0<d) (size:65600*d^2≤p) :
    d*S.card<p := by
  by_contra! no
  have hp:0<p:=(Tree.prime p).pos
  have l:16*d<S.card:=by
    by_contra! e
    nlinarith [Nat.mul_le_mul_left d e]
  have od:2*(p/2)+1=p:=by
    have := (Tree.prime p).odd_of_ne_two (by nlinarith)
    obtain ⟨k,w⟩:=this
    omega
  have bd:=h.estimate od (show 1≤40*d by omega) (by nlinarith) (by omega)
  nlinarith only [bd,Nat.mul_le_mul_right S.card no,Nat.mul_lt_mul_of_pos_left l hp]

#print axioms Family.sparse
end
end Torus.Chord
