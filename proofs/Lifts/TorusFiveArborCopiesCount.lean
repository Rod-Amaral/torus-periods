import TorusFiveArborCopiesCoincide
namespace Torus.Projection.Box.Copies.Secant
open Finset Torus.Shear Rigid Torus.Pencil Torus.Tree Torus.Paired
open scoped Classical
variable {ι κ:Type} {p q a b k m n r s t d:ℕ} [Fact p.Prime]
variable {f:ι→Point} {V W U:Finset ι} {i j l:ι}
variable {x y z u v w c d:ZMod p} {A B:ZMod p→ZMod p}

theorem Scene.include_piece (H:Scene p (2^b) f V W) (P:23≤p)
    (Y:∀i∈W,(f i).1 ≡ 1 [ZMOD 2]) (I:i∈common p f V W):
    ∃S:Finset ι,S⊆common p f V W ∧ S.card=p ∧ ∀j∈V,(j∈S ↔ bottom p f j=bottom p f i):=by
  obtain ⟨K,l,L,E⟩:=mem_filter.mp I
  let S:=Rigid.piece f V (bottom p f i)
  have N:S.Nonempty:=⟨i,mem_filter.mpr ⟨K,rfl⟩⟩
  refine ⟨S,?_,by rw [(H.left.frame (by omega) H.vc N).2,ZMod.card],?_⟩
  · intro j J
    obtain ⟨T,U⟩:=mem_filter.mp J
    exact H.share P Y T L (U.trans E.2.1)
  exact fun j J=>⟨fun F=>(mem_filter.mp F).2,fun D=>mem_filter.mpr ⟨J,D⟩⟩

theorem Scene.count (H:Scene p (2^b) f V W) (P:23≤p)
    (Y:∀i∈W,(f i).1 ≡ 1 [ZMOD 2]):
    (common p f V W).card=0 ∨ (common p f V W).card=p ∨ (common p f V W).card=2*p:=by
  let C:=common p f V W
  have B:C⊆V:=filter_subset _ _
  rcases C.eq_empty_or_nonempty with E|⟨i,I⟩
  · exact Or.inl (card_eq_zero.mpr E)
  obtain ⟨S,U,E,F⟩:=H.include_piece P Y I
  right
  rcases (card_le_card U).eq_or_lt with G|G
  · exact Or.inl (G.symm.trans E)
  obtain ⟨j,J,N⟩:=exists_mem_notMem_of_card_lt_card G
  obtain ⟨T,Z,Q,R⟩:=H.include_piece P Y J
  have D:Disjoint S T:=by
    apply disjoint_left.mpr
    intro l L M
    have X:=B (U L)
    exact N ((F j (B J)).mpr (((R l X).mp M).symm.trans ((F l X).mp L)))
  have L:=card_le_card (union_subset U Z)
  rw [card_union_of_disjoint D,E,Q] at L
  have K:=card_le_card B
  rw [H.vc] at K
  right
  change C.card=2*p
  change p+p≤C.card at L
  omega

#print axioms Scene.count

end Torus.Projection.Box.Copies.Secant
