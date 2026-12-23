import TorusFiveArborCopiesCompressed
namespace Torus.Projection.Box.Copies.Secant
open Finset Torus.Shear Rigid Torus.Pencil Torus.Tree Torus.Paired
open scoped Classical
variable {ι κ:Type} {p q a b k m n r s t d:ℕ} [Fact p.Prime]
variable {f:ι→Point} {V W U:Finset ι} {i j l:ι}
namespace Build
variable {F:Fin 3×Fin p→Point}

omit [Fact p.Prime] in
theorem onto:Function.Surjective (slot (p:=p)):=by
  rintro ⟨i,x⟩
  have E:i=0 ∨ i=1 ∨ i=2:=by omega
  rcases E with rfl|rfl|rfl
  · exact ⟨(0,0,x),rfl⟩
  · exact ⟨(0,1,x),rfl⟩
  exact ⟨(1,1,x),rfl⟩

theorem middle (P:2<p) (M:p<2^b):3*p∈possible p (2^b):=by
  have C:=(Nat.coprime_primes (prime p) Nat.prime_two).mpr (show p≠2 by omega)
  have D:=(C.mul_left (C.pow_left 2))
  have E:=D.mul_right (D.pow_right b)
  obtain ⟨F,Q⟩:=three P
  choose f A B X Y using fun i:Id p=>glue E (F (slot i)) (aux i)
  refine ⟨Id p,inferInstance,f,size p,?_,?_⟩
  · intro i j l I J L G
    obtain ⟨U,V⟩:=(Torus.split E _ _ _).mp G
    exact separate M Q I J L (line_congr (X i) (Y i) (X j) (Y j) (X l) (Y l) V)
      (line_congr (A i) (B i) (A j) (B j) (A l) (B l) U)
  simpa using projected onto (distinct P.le (by decide) Q) A B

#print axioms middle

end Build

end Torus.Projection.Box.Copies.Secant
