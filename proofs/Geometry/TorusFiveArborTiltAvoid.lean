import TorusFiveArborTiltShort
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

variable [Fintype ι]

theorem Partition.avoid {u:Point} (many:2≤k)
    (H:Partition p a (extra f u) k univ):∃g,Layer p a f univ g:=by
  obtain ⟨G,L,N⟩:=H.enumerate
  obtain ⟨i,X⟩:∃i:Fin k,∀x:ℤ,G i x≠none:=by
    by_contra! h
    obtain ⟨s,S⟩:=h ⟨0,by omega⟩
    obtain ⟨t,T⟩:=h ⟨1,by omega⟩
    have Q:=congrArg Fin.val (N _ _ _ _ (S.trans T.symm))
    exact Nat.zero_ne_one Q
  have E:∀x:ℤ,∃j:ι,G i x=some j:=by
    intro x
    cases C:G i x with
    | none=>exact (X x C).elim
    | some j=>exact ⟨j,rfl⟩
  choose g e using E
  refine ⟨g,fun _=>mem_univ _,?_,?_,?_⟩
  · intro x
    have U:=(L i).col x
    rw [e] at U
    exact U
  · intro x y he
    exact Option.some.inj (((e x).symm.trans ((L i).periodic x y he)).trans (e y))
  intro d hd x y he
  have U:=(L i).strict d hd x y he
  rw [e,e] at U
  exact U

theorem shortLayer (hp:p.Prime) [NeZero (p^a)] (many:2≤k)
    (size:Fintype.card ι+1=p^a*k) (B:AtMost (p^a) k f):
    ∃g,Layer p a f univ g:=
  ((affine_iff.mp (fillOne size B)).partition hp).avoid many

#print axioms shortLayer

end Torus.Projection
