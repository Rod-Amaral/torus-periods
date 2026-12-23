import TorusFiveArborAntiRule
namespace Torus.Projection.Box.Copies.Secant
open Finset Torus.Shear Rigid Torus.Pencil Torus.Tree Torus.Paired
open scoped Classical
variable {ι κ:Type} {p q a b k m n r s t d:ℕ}
variable {f:ι→Point} {V W U:Finset ι} {i j l:ι}


namespace Opposite
variable {d₀ e h:ℕ} {A₀ B₀ C₀:Point}

variable {x y z:Item m p}

variable [Fact p.Prime]

def origin (M:1<m) (p:ℕ) [Fact p.Prime]:Item m p:=
  ((0,⟨0,by omega⟩),⟨0,(prime p).pos⟩)

def other (M:1<m) (p:ℕ) [Fact p.Prime]:Item m p:=
  ((0,⟨1,M⟩),⟨0,(prime p).pos⟩)

theorem duplicate (M:1<m):
    shade p (p^2) graph (origin M p)=shade p (p^2) graph (other M p):=by
  simp [shade,graph,origin,other,base,special]

theorem only (W:1<m) (M:2*m≤p) (I:x≠y)
    (H:shade p (p^2) graph x=shade p (p^2) graph y):
    x=origin W p ∨ y=origin W p:=by
  obtain ⟨A,B,C⟩:=equivalent H
  rw [abscissa,abscissa] at A
  rw [low_bit,low_bit] at B
  rw [high_bit M,high_bit M] at C
  have K:=col_inj A
  have L:x.1≠y.1:=fun E=>I (Prod.ext E K)
  obtain ⟨X,Y,N⟩:=labels L (((ZMod.natCast_eq_natCast_iff ..).mp B).eq_of_lt_of_lt
    ((below x.1).trans_le M) ((below y.1).trans_le M))
  have U:(x.1.2.val:ZMod p)≠y.1.2.val:=by
    intro E
    exact N (Fin.ext (((ZMod.natCast_eq_natCast_iff ..).mp E).eq_of_lt_of_lt
      (by omega) (by omega)))
  unfold value at C
  rw [←A] at C
  have V:pos x=0:=by
    by_contra D
    exact U (mul_right_cancel₀ D (add_left_cancel C))
  have F₁:x.2.val=0:=by
    have B₁:(x.2.val:ZMod p)=↑(0:ℕ):=by simpa [pos] using V
    exact ((ZMod.natCast_eq_natCast_iff ..).mp B₁).eq_of_lt_of_lt x.2.isLt (prime p).pos
  simp only [origin,Prod.ext_iff,Fin.ext_iff]
  unfold special at X Y
  omega

theorem size (W:1<m) (M:2*m≤p):
    (support p (p^2) (graph (m:=m) (p:=p))).card=2*(m*p)-1:=by
  let V:=(univ:Finset (Item m p)).erase (origin W p)
  let g:=shade p (p^2) (graph (m:=m) (p:=p))
  have D:other W p≠origin W p:=by simp [other,origin]
  have E:support p (p^2) (graph (m:=m) (p:=p))=V.image g:=by
    apply Subset.antisymm _ (image_mono _ (subset_univ _))
    intro z Z
    obtain ⟨i,_,rfl⟩:=mem_image.mp Z
    by_cases I:i=origin W p
    · subst i
      exact mem_image.mpr ⟨other W p,mem_erase.mpr ⟨D,mem_univ _⟩,(duplicate W).symm⟩
    exact mem_image_of_mem _ (mem_erase.mpr ⟨I,mem_univ _⟩)
  have J:Set.InjOn g ↑V:=by
    intro x X y Y Z
    by_contra I
    exact (only W M I Z).elim (mem_erase.mp X).1 (mem_erase.mp Y).1
  rw [E,card_image_of_injOn J,card_erase_of_mem (mem_univ _)]
  simp [Item,Place,mul_assoc]

#print axioms size

end Opposite

end Torus.Projection.Box.Copies.Secant
