import TorusFiveArborCopiesEnds
namespace Torus.Projection.Box.Copies.Secant
open Finset Torus.Shear Rigid Torus.Pencil Torus.Tree Torus.Paired
open scoped Classical
variable {ι κ:Type} {p q a b k m n r s t d:ℕ} [Fact p.Prime]
variable {f:ι→Point} {V W U:Finset ι} {i j l:ι}
variable {x y z u v w c d:ZMod p} {A B:ZMod p→ZMod p}

open Energy

theorem none_zero (P:2<p) (T:t∈possible p (2^0)):False:=by
  obtain ⟨α,I,g,J,H,_⟩:=T
  have C:=(Nat.coprime_primes Nat.prime_two (prime p)).mpr (show 2≠p by omega)
  have D:(2*1).Coprime (p*p^2):=by simpa using C.mul_right (C.pow_right 2)
  have K:Cap (2*p) (1*p^2) g:=by rw [mul_comm 2,mul_comm 1];exact H
  have B:=bound_sum (prime p).pos (ofAtMost (projectionBound (by decide:0<2) D K))
  rw [card_univ,J,one_column (by decide)] at B
  omega

theorem spectrum (P:23≤p):t∈possible p (2^b) ↔
    0<b ∧ (t=4*p ∨ t=3*p ∧ p<2^b ∨ t=2*p ∧ 2*p≤2^b):=by
  constructor
  · intro T
    exact ⟨Nat.pos_of_ne_zero (fun Z=>none_zero (by omega) (Z ▸ T)),restriction P T⟩
  rintro ⟨B,rfl|⟨rfl,L⟩|⟨rfl,L⟩⟩
  · exact Build.high (by omega) B
  · exact Build.middle (by omega) L
  exact Build.low (by omega) L

theorem spectrum58:possible 29 32={87,116}:=by
  let :Fact (Nat.Prime 29):=⟨by decide⟩
  ext t
  change t∈possible 29 (2^5) ↔ t=87 ∨ t=116
  rw [spectrum (by decide)]
  omega

#print axioms spectrum
#print axioms spectrum58

end Torus.Projection.Box.Copies.Secant
