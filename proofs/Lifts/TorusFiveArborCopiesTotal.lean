import TorusFiveArborCopiesCeiling
namespace Torus.Projection.Box.Copies.Secant
open Finset Torus.Shear Rigid Torus.Pencil Torus.Tree Torus.Paired
open scoped Classical
variable {ι κ:Type} {p q a b k m n r s t d:ℕ} [Fact p.Prime]
variable {f:ι→Point} {V W U:Finset ι} {i j l:ι}
variable {x y z u v w c d:ZMod p} {A B:ZMod p→ZMod p}

theorem equivalent (E:shade p (p^2) f i=shade p (p^2) f j):Same p f i j:=by
  obtain ⟨X,Y⟩:=Prod.mk.inj E
  obtain ⟨L,R⟩:=(TwoAxes.peel_digit (prime p) _ _ 1).mp Y
  rw [pow_one] at R
  exact ⟨(ZMod.intCast_eq_intCast_iff ..).mpr X,(ZMod.intCast_eq_intCast_iff ..).mpr L,
    (ZMod.intCast_eq_intCast_iff ..).mpr R⟩

omit [Fact p.Prime] in
theorem inject (E:2<V.card) (H:safe r s f V):Set.InjOn (shade r s f) V:=by
  intro i I j J Z
  by_contra D
  obtain ⟨l,L,U⟩:=exists_mem_notMem_of_card_lt_card
    (show ({i,j}:Finset ι).card<V.card from card_le_two.trans_lt E)
  simp only [mem_insert,mem_singleton,not_or] at U
  exact H i I j J l L D (Ne.symm U.1) (Ne.symm U.2) (shade_line.mp (dup (Or.inl Z)))

variable [Fintype ι]

theorem Scene.total (H:Scene p n f V W) (P:2<p) (E:V∪W=univ):
    (support p (p^2) f).card+(common p f V W).card=4*p:=by
  let g:=shade p (p^2) f
  have I:Set.InjOn g V:=inject (by rw [H.vc];omega) H.left
  have J:Set.InjOn g W:=inject (by rw [H.wc];omega) H.right
  have D:(V.image g)∩(W.image g)=(common p f V W).image g:=by
    ext x
    constructor
    · intro X
      obtain ⟨Y,Z⟩:=mem_inter.mp X
      obtain ⟨i,U,rfl⟩:=mem_image.mp Y
      obtain ⟨j,L,T⟩:=mem_image.mp Z
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨U,j,L,equivalent T.symm⟩,rfl⟩
    intro X
    obtain ⟨i,U,rfl⟩:=mem_image.mp X
    obtain ⟨M,j,K,F⟩:=mem_filter.mp U
    exact mem_inter.mpr ⟨mem_image_of_mem _ M,mem_image.mpr ⟨j,K,(identical F).symm⟩⟩
  have C:Set.InjOn g ↑(common p f V W):=I.mono (show (↑(common p f V W):Set ι)⊆V from
    fun _ X=>(mem_filter.mp X).1)
  have Q:=card_union_add_card_inter (V.image g) (W.image g)
  rw [←image_union,E,D,card_image_of_injOn I,card_image_of_injOn J,
    card_image_of_injOn C,H.vc,H.wc] at Q
  exact Q.trans (by ring)

#print axioms Scene.total

end Torus.Projection.Box.Copies.Secant
