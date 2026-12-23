import TorusFiveArborOrbitRayExample
namespace Torus.Near.Trit
open Finset Tall
open scoped Classical
variable {b t p N k : ℕ} {I : Type} {U V:Finset I} {w:I→Fin t} {f:I→Point}
local notation "F" => ZMod 3
variable {x y z:Fin t} {i j l:I} {c:F}


theorem Board.unique_axis (h:Board b U f w) (A:i∈heavy U w) (B:j∈U)
    (K:axis b f i=axis b f j):i=j:=by
  simp only [axis,Prod.mk.injEq,slope] at K
  obtain ⟨⟨P,Q⟩,Y⟩:=K
  apply h.exclusive A B
  · linear_combination 2*P-Q
  have X:top f i=top f j:=by linear_combination P-Q
  have D: (f i).2 % 3 = (f j).2 % 3:=(ZMod.intCast_eq_intCast_iff _ _ 3).mp X
  have W: (f i).2/3 ≡ (f j).2/3 [ZMOD (3^b:ℕ)]:=(ZMod.intCast_eq_intCast_iff _ _ _).mp Y
  rw [pow_succ',Nat.cast_mul]
  have E:=(W.mul_left' (c:=(3:ℤ))).add_left ((f i).2%3)
  rw [Int.emod_add_mul_ediv,D,Int.emod_add_mul_ediv] at E
  exact E

theorem Board.spare (h:Board b U f w) (z:Fin t) (S T:Finset F)
    (L:∀i∈U,w i≠z→slope f 1 i∈S) (R:∀i∈U,w i≠z→slope f 2 i∈T)
    (Y:i∈U) (M:i∉heavy U w) (W:w i≠z) (A:(fibre U w z).card≤2):
    2*(rich U w 2).card≤S.card*T.card*3^b+1:=by
  let V:=heavy U w \ fibre U w z
  have P:insert (axis b f i) (V.image (axis b f))⊆(S ×ˢ T) ×ˢ (univ:Finset (ZMod (3^b))):=by
    apply insert_subset (mem_product.mpr ⟨mem_product.mpr ⟨L i Y W,R i Y W⟩,mem_univ _⟩)
    intro x X
    obtain ⟨j,J,rfl⟩:=mem_image.mp X
    obtain ⟨J,B⟩:=mem_sdiff.mp J
    have H:=(mem_filter.mp J).1
    have C:w j≠z:=fun N=>B (mem_fibre.mpr ⟨H,N⟩)
    exact mem_product.mpr ⟨mem_product.mpr ⟨L j H C,R j H C⟩,mem_univ _⟩
  have I:Set.InjOn (axis b f) (V:Set I):=h.axis_injective.mono
    (by intro j X;exact (mem_sdiff.mp X).1)
  have J:axis b f i∉V.image (axis b f):=by
    intro N
    obtain ⟨j,K,E⟩:=mem_image.mp N
    have H:=(mem_sdiff.mp K).1
    exact M (h.unique_axis H Y E ▸ H)
  have K:=card_le_card P
  rw [card_insert_of_notMem J,card_image_of_injOn I,card_product,card_product,card_univ,ZMod.card] at K
  have Q:heavy U w⊆V∪fibre U w z:=by
    intro j D
    by_cases H:j∈fibre U w z
    · exact mem_union_right _ H
    exact mem_union_left _ (mem_sdiff.mpr ⟨D,H⟩)
  have V₁:=(enough U w).trans ((card_le_card Q).trans (card_union_le _ _))
  omega

end Torus.Near.Trit
