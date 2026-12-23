import TorusFiveArborCopiesApart
namespace Torus.Projection.Box.Copies.Secant
open Finset Torus.Shear Rigid Torus.Pencil Torus.Tree Torus.Paired
open scoped Classical
variable {ι κ:Type} {p q a b k m n r s t d:ℕ} [Fact p.Prime]
variable {f:ι→Point} {V W U:Finset ι} {i j l:ι}
namespace Build
variable {F:Fin 3×Fin p→Point}

theorem three (P:2<p):∃F,Valid p (p^2) 3 F:=by
  have K:=valid_iff (p:=p) (a:=1) (b:=2) (t:=3) (by decide) (by decide)
  rw [heightIndex,pow_one,formula_odd_prime p (prime p) P,
    Nat.factorization_pow_self (prime p)] at K
  exact K.mpr (by simpa using (show 3≤p from P))

theorem upper (P:2<p) (M:p<2^b):
    ∃f:Id p→Point,Cap (p*2) (p^2*2^b) f ∧ (support p (p^2) f).card≤3*p:=by
  have C:=(Nat.coprime_primes (prime p) Nat.prime_two).mpr (show p≠2 by omega)
  have D:=(C.mul_left (C.pow_left 2))
  have E:=D.mul_right (D.pow_right b)
  obtain ⟨F,Q⟩:=three P
  choose f A B X Y using fun i:Id p=>glue E (F (slot i)) (aux i)
  refine ⟨f,?_,?_⟩
  · intro i j l I J L G
    obtain ⟨U,V⟩:=(Torus.split E _ _ _).mp G
    exact separate M Q I J L (line_congr (X i) (Y i) (X j) (Y j) (X l) (Y l) V)
      (line_congr (A i) (B i) (A j) (B j) (A l) (B l) U)
  have S:support p (p^2) f⊆support p (p^2) F:=by
    intro w W
    obtain ⟨i,_,rfl⟩:=mem_image.mp W
    exact mem_image.mpr ⟨slot i,mem_univ _,Prod.ext (A i).symm (B i).symm⟩
  apply (card_le_card S).trans
  unfold support
  exact card_image_le.trans (by simp)

theorem size (p:ℕ):Fintype.card (Id p)=4*p:=by simp [Id];ring

#print axioms upper

end Build

end Torus.Projection.Box.Copies.Secant
