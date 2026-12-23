import TorusFiveArborPanelBundle
namespace Torus.Chain.Panel
open Finset Torus.Tree Torus.Pencil Torus.Square
open scoped Classical
variable {p n t d : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i j k x y w r a b c : ZMod p}

variable {f g : ZMod p → ZMod p} {S T:Finset (ZMod p)}
variable {M:ZMod p→Finset (ZMod p)}

variable (G:Window p n t z) (P:Bundle t z a g M)
include G P


theorem price (X:x∈M i) (J:i∈T) (U:∀j∈T,(M j).Nonempty)
    (I:Set.InjOn (slope g i) ↑(T.erase i)) : (M i).card + T.card ≤ p+1 := by
  let f:=face (t+2) z i
  obtain ⟨B,L⟩:=sameRow G P i
  have K {y:ZMod p} (Y:y∈(M i).erase x):slope f x y≠0:=by
    obtain ⟨N,Y⟩:=mem_erase.mp Y
    exact div_ne_zero (sub_ne_zero.mpr (fun e=>N (L Y X e))) (sub_ne_zero.mpr N)
  have D {j:ZMod p} (Y:j∈T.erase i):slope g i j≠0:=by
    obtain ⟨N,Y⟩:=mem_erase.mp Y
    obtain ⟨u,F⟩:=U j Y
    exact div_ne_zero (sub_ne_zero.mpr (separateRow G P N X F)) (sub_ne_zero.mpr N)
  have A:Set.InjOn (slope f x) ↑((M i).erase x):=by
    intro y Y w W E
    exact B.unique G.good X (mem_erase.mp Y).2 (mem_erase.mp W).2 (mem_erase.mp Y).1
      (mem_erase.mp W).1 (K W) E rfl
  let V:=((M i).erase x).image (slope f x)
  let W:=(T.erase i).image (slope g i)
  have E:Disjoint V W:=by
    apply disjoint_left.mpr
    intro r R F
    obtain ⟨y,Y,rfl⟩:=mem_image.mp R
    obtain ⟨j,M,Q⟩:=mem_image.mp F
    obtain ⟨N,M⟩:=mem_erase.mp M
    obtain ⟨u,Z⟩:=U j M
    apply exclusive G.good (K Y) N (mem_erase.mp Y).1 (occupy G P N X Z Q)
    rw [slope,div_mul_cancel₀ _ (sub_ne_zero.mpr (mem_erase.mp Y).1)]
    exact B _ X _ (mem_erase.mp Y).2
  have C:V∪W ⊆ univ.erase 0:=by
    intro r R
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rcases mem_union.mp R with F|F
    · obtain ⟨_,Y,rfl⟩:=mem_image.mp F
      exact K Y
    obtain ⟨_,Y,rfl⟩:=mem_image.mp F
    exact D Y
  have H:=card_le_card C
  rw [card_union_of_disjoint E,card_erase_of_mem (mem_univ _),card_univ,ZMod.card] at H
  unfold V W at H
  rw [card_image_of_injOn A,card_image_of_injOn I,card_erase_of_mem X,card_erase_of_mem J] at H
  have:=(prime p).pos
  omega

end Torus.Chain.Panel
