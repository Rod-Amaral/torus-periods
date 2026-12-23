import TorusFiveArborOrbitRayEastExample
namespace Torus.Near
open Finset Tall Trit
open scoped Classical
variable {a b d t p m n N u v r s:ℕ} {I J:Type} [Fintype I] {f:I→Point} {w:I→Fin t}

def place (m n:ℕ) (f:I→Point) (i:I):ZMod m×ZMod n:=(base m f i,(f i).2)

theorem Rainbow.unique_cell (H:Rainbow m n f w)
    (J:∀i j,w i=w j→base m f i=base m f j→i=j)
    {i j:I} (M:i∈heavy univ w) (Z:place m n f i=place m n f j):i=j:=by
  by_contra D
  obtain ⟨C,E⟩:=mem_filter.mp M
  obtain ⟨k,K,L⟩:=exists_mem_notMem_of_card_lt_card
    (show ({i}:Finset I).card<(fibre univ w (w i)).card by rw [card_singleton];exact mem_rich.mp E)
  have ik:i≠k:=fun e=>L (mem_singleton.mpr e.symm)
  have X:base m f i=base m f j:=congrArg Prod.fst Z
  have kj:k≠j:=fun M=>ik (J i k (mem_fibre.mp K).2.symm (by rw [M];exact X))
  have Y:(f i).2≡(f j).2 [ZMOD n]:=(ZMod.intCast_eq_intCast_iff _ _ n).mp (congrArg Prod.snd Z)
  have Q:(f i).1≡(f j).1 [ZMOD m]:=(ZMod.intCast_eq_intCast_iff _ _ m).mp X
  apply (H i k j ik D kj ?_).1 (mem_fibre.mp K).2.symm
  refine ⟨1,0,(f k).1-(f i).1,(f k).2-(f i).2,by simp,by simp,?_,?_⟩
  · rw [zero_mul];simpa using Q.symm.sub_right (f i).1
  rw [zero_mul];simpa using Y.symm.sub_right (f i).2

theorem Rainbow.blank [NeZero m] [NeZero n] (H:Rainbow m n f w)
    (J:∀i j,w i=w j→base m f i=base m f j→i=j) (R:m*n<Fintype.card I):
    (heavy univ w).card<m*n:=by
  by_contra! h
  have V:Set.InjOn (place m n f) ↑(heavy univ w):=fun _ x _ _=>H.unique_cell J x
  have E:(heavy univ w).image (place m n f)=univ:=by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_of_injOn V,card_univ,Fintype.card_prod,ZMod.card,ZMod.card]
    exact h
  have T:univ⊆heavy univ w:=by
    intro i _
    obtain ⟨j,L,B⟩:=mem_image.mp (show place m n f i∈(heavy univ w).image (place m n f)
      from E.symm ▸ mem_univ _)
    exact H.unique_cell J L B ▸ L
  have W:=congrArg card E
  rw [card_image_of_injOn V,card_univ,Fintype.card_prod,ZMod.card,ZMod.card] at W
  exact R.not_ge (by simpa only [card_univ,W] using card_le_card T)

end Torus.Near
