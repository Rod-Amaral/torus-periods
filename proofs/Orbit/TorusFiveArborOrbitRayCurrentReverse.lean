import TorusFiveArborOrbitRayCurrent
namespace Torus.Duplex.Ridge.Current
open Finset
open scoped Classical
noncomputable section
variable {q k d n:ℕ} [Fact q.Prime]
local notation "K" => ZMod q
variable {S T:Finset (ZMod q)} {u v w a b c:ZMod q} {f g h:ZMod q→ZMod q}


theorem defect (H:Function.Injective f):
    (gap T f).card+2*(T ∪ T.image f).card≤q+2*T.card:=by
  let V:=T.image f
  have B:(gap T f).image f⊆(T∩V) ∪ (T∪V)ᶜ:=by
    intro x h
    obtain ⟨y,I,rfl⟩:=mem_image.mp h
    have D:=bad.mp I
    by_cases J:y∈T
    · exact mem_union_left _ (mem_inter.mpr ⟨D.mpr J,mem_image_of_mem _ J⟩)
    have E:f y∉V:=by
      intro K₀
      obtain ⟨z,Z,W⟩:=mem_image.mp K₀
      exact J (H W ▸ Z)
    exact mem_union_right _ (mem_compl.mpr (by simp [E,D,J]))
  have C:=(card_le_card B).trans (card_union_le _ _)
  rw [card_image_of_injective _ H] at C
  have U:=card_union_add_card_inter T V
  have G:V.card=T.card:=card_image_of_injective _ H
  have L:=card_add_card_compl (T∪V)
  rw [ZMod.card] at L
  change (gap T f).card+2*(T ∪ V).card≤q+2*T.card
  omega

def hom (v a x:K):K:=v+a*(x-v)
theorem hom_inj (H:a≠0):Function.Injective (hom v a):=by
  intro x y W
  exact sub_left_inj.mp (mul_left_cancel₀ H (add_left_cancel W))

theorem reverse {Z:Finset (ZMod q)} (A:c≠0) (B:c≠1)
    (D:100*T.card≤51*q) (E:100*(q-Z.card)≤q)
    (C:Z⊆T.image (hom v c) ∪ T.image (hom v (1-c))):
    close T (hom v ((1-c)/c)):=by
  let f:=hom v ((1-c)/c)
  have J:Function.Injective f:=hom_inj (div_ne_zero (sub_ne_zero.mpr B.symm) A)
  have V:Z⊆(T∪T.image f).image (hom v c):=by
    rw [image_union,image_image]
    have F:hom v c ∘ f=hom v (1-c):=by
      funext x
      simp only [Function.comp_apply,f,hom,add_sub_cancel_left]
      field_simp
    rw [F]
    exact C
  have W:=(card_le_card V).trans card_image_le
  have U:=defect (T:=T) J
  exact ⟨J,by change 25*(gap T f).card≤q;omega⟩

end
end Torus.Duplex.Ridge.Current
