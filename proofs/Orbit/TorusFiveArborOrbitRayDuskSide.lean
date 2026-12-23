import TorusFiveArborOrbitRayDuskJoin
namespace Torus.Duplex.Dusk
open Finset
open scoped Classical
noncomputable section
variable {α:Type} {U V W:Finset α} {x y v a b:α} {n k:ℕ}

variable {G:Net α} {f g:α→Hue}

theorem reassign (_A:a∈U) (N:a≠b) (M:Proper G U f)
    (L:∀g:α→Hue,Proper G U g→g a=g b):
    3≤(near G U a).card:=by
  by_contra! R
  let S:=insert (f b) ((near G U a).image f)
  have V:S.card<4:=by
    have H:=card_insert_le (f b) ((near G U a).image f)
    have T:=card_image_le (s:=near G U a) (f:=f)
    unfold S
    omega
  obtain ⟨c,C⟩:=spare V
  let g:=fun x=>if x=a then c else f x
  have P (x) (X:x∈U) (E:G.edge a x):g a≠g x:=by
    have D:x≠a:=fun h=>G.no _ (h ▸ E)
    simp only [g,ite_eq_left rfl,ite_eq_right D]
    exact fun h=>C (mem_insert_of_mem (mem_image.mpr ⟨x,neighbors.mpr ⟨X,E⟩,h.symm⟩))
  apply C
  apply mem_insert.mpr
  left
  have H:g a=g b:=by
    apply L
    intro x X y Y E
    by_cases D:x=a
    · subst x;exact P y Y E
    by_cases U:y=a
    · subst y;exact (P x X (G.sym E)).symm
    simp only [g,ite_eq_right D,ite_eq_right U]
    exact M x X y Y E
  simpa only [g,ite_eq_left rfl,ite_eq_right N.symm] using H

theorem Core.narrow (C:Core G U W a b) (D:Bound G U 4)
    (X:x∈W) (A:¬G.edge x a) (B:¬G.edge x b)
    (L:3≤(near G (other W U a b) x).card):(near G W x).card≤1:=by
  have K:Disjoint (near G W x) (near G (other W U a b) x):=by
    apply disjoint_left.mpr
    intro y I J
    obtain ⟨H,E⟩:=neighbors.mp J
    rcases mem_insert.mp H with rfl|H
    · exact A E
    rcases mem_insert.mp H with rfl|H
    · exact B E
    exact (mem_sdiff.mp H).2 (neighbors.mp I).1
  have T:=D x (C.inside X)
  have V:=(card_le_card (union_subset (near_mono (G:=G) C.inside x)
    (near_mono C.rest x))).trans T
  rw [card_union_of_disjoint K] at V
  omega

theorem Core.spread (C:Core G U W a b) (_N:a≠b) (E:¬G.edge a b) (J:Proper G W f)
    (A:(near G W a).card≤1) (B:(near G W b).card≤1):False:=by
  have H:((near G W a ∪ near G W b).image f).card<4:=by
    apply card_image_le.trans_lt
    apply (card_union_le _ _).trans_lt
    omega
  obtain ⟨c,T⟩:=spare H
  let g:=fun x=>if x=a ∨ x=b then c else f x
  have M (x y) (L:x=a ∨ x=b) (Y:y∈W) (D:G.edge x y):g x≠g y:=by
    have V:¬(y=a ∨ y=b):=by
      rintro (rfl|rfl) <;> rcases L with rfl|rfl
      · exact G.no _ D
      · exact E (G.sym D)
      · exact E D
      exact G.no _ D
    simp only [g,ite_eq_left L,ite_eq_right V]
    intro H
    apply T
    refine mem_image.mpr ⟨y,mem_union.mpr ?_,H.symm⟩
    rcases L with rfl|rfl
    · exact .inl (neighbors.mpr ⟨Y,D⟩)
    exact .inr (neighbors.mpr ⟨Y,D⟩)
  apply C.fails
  refine ⟨g,?_,by simp [g]⟩
  intro x X y Y D
  by_cases L:x=a ∨ x=b
  · exact M x y L Y D
  by_cases K:y=a ∨ y=b
  · exact (M y x K X (G.sym D)).symm
  simp only [g,ite_eq_right L,ite_eq_right K]
  exact J x X y Y D

end
end Torus.Duplex.Dusk
