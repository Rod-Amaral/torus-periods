import TorusFiveArborOrbitRayAxis
namespace Torus.Near.Trit
open Finset Tall
open scoped Classical
variable {b t p N k : ℕ} {I : Type} {U V:Finset I} {w:I→Fin t} {f:I→Point}
local notation "F" => ZMod 3
variable {x y z:Fin t} {i j l:I} {c:F}

theorem Board.trim (h:Board b U f w) (z:Fin t) (S T:Finset F)
    (L:∀i∈U,w i≠z→slope f 1 i∈S) (R:∀i∈U,w i≠z→slope f 2 i∈T):
    2*(rich U w 2).card≤S.card*T.card*3^b+3:=by
  let V:=heavy U w \ fibre U w z
  have P:V.image (axis b f)⊆(S ×ˢ T) ×ˢ (univ:Finset (ZMod (3^b))):=by
    intro x X
    obtain ⟨i,A,rfl⟩:=mem_image.mp X
    obtain ⟨A,B⟩:=mem_sdiff.mp A
    have H:=(mem_filter.mp A).1
    have C:w i≠z:=fun N=>B (mem_fibre.mpr ⟨H,N⟩)
    exact mem_product.mpr ⟨mem_product.mpr ⟨L i H C,R i H C⟩,mem_univ _⟩
  have I:Set.InjOn (axis b f) (V:Set I):=h.axis_injective.mono
    (by intro i A;exact (mem_sdiff.mp A).1)
  have K:=card_le_card P
  rw [card_image_of_injOn I,card_product,card_product,card_univ,ZMod.card] at K
  have Q:heavy U w⊆V∪fibre U w z:=by
    intro i A
    by_cases M:i∈fibre U w z
    · exact mem_union_right _ M
    exact mem_union_left _ (mem_sdiff.mpr ⟨A,M⟩)
  exact (enough U w).trans ((card_le_card Q).trans
    ((card_union_le _ _).trans (Nat.add_le_add K (h.max z))))

theorem Board.avoid (h:Board b U f w) (D:Split U f w z c):
    ∃S:Finset F,S.card=2 ∧ ∀i∈U,w i≠z→slope f c i∈S:=by
  obtain ⟨i,A,j,B,N,E⟩:=D
  refine ⟨univ.erase (slope f c i),by simp [card_erase_of_mem,ZMod.card],?_⟩
  intro l L H
  exact mem_erase.mpr ⟨(h.block A B N E L H).symm,mem_univ _⟩

theorem Board.one_split (h:Board b U f w) (D:¬Solid U f w):
    ∃z,Split U f w z 1 ∨ Split U f w z 2:=by
  unfold Solid at D
  push Not at D
  obtain ⟨i,A,j,B,E,N⟩:=D
  have V:i∈fibre U w (w i):=mem_fibre.mpr ⟨A,rfl⟩
  have W:j∈fibre U w (w i):=mem_fibre.mpr ⟨B,E.symm⟩
  have K:i≠j:=fun L=>N (by rw [L])
  have P:∀a b c d:F,a≠b→c≠d→a-1*c=b-1*d ∨ a-2*c=b-2*d:=by decide
  refine ⟨w i,?_⟩
  rcases P (col f i) (col f j) (top f i) (top f j) (fun L=>K (h.inj _ V W L)) N with R|R
  · exact Or.inl ⟨i,V,j,W,K,R⟩
  exact Or.inr ⟨i,V,j,W,K,R⟩

end Torus.Near.Trit
