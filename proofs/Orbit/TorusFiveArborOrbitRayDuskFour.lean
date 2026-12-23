import TorusFiveArborOrbitRayDuskSide
namespace Torus.Duplex.Dusk
open Finset
open scoped Classical
noncomputable section
variable {α:Type} {U V W:Finset α} {x y v a b:α} {n k:ℕ}

variable {G:Net α} {f g:α→Hue}

theorem Core.opened (C:Core G U W a b) (E:¬G.edge a b):∃x∈W,x≠a ∧ x≠b:=by
  by_contra! L
  apply C.fails
  refine ⟨fun _=>0,?_,rfl⟩
  intro x X y Y D
  have K (x) (H:x∈W):x=a ∨ x=b:=or_iff_not_imp_left.mpr (L x H)
  rcases K x X with rfl|rfl <;> rcases K y Y with rfl|rfl
  · exact (G.no _ D).elim
  · exact (E D).elim
  · exact (E (G.sym D)).elim
  exact (G.no _ D).elim

theorem Core.drop (C:Core G U W a b) (E:¬G.edge a b):
    (other W U a b).card<U.card:=by
  obtain ⟨x,X,P,Q⟩:=C.opened E
  have L:¬U⊆other W U a b:=by
    intro H
    have V:=H (C.inside X)
    rcases mem_insert.mp V with G|G
    · exact P G
    rcases mem_insert.mp G with N|N
    · exact Q N
    exact (mem_sdiff.mp N).2 X
  exact card_lt_card ⟨C.rest,L⟩

theorem finish (D:Bound G U 4) (S:Sparse G U) (L:¬Four G U)
    (I:∀W:Finset α,W⊆U → W.card<U.card → Four G W):False:=by
  obtain ⟨v,V,a,A,b,B,P,Q,N,E⟩:=pair D S L I
  obtain ⟨W,C⟩:=core A B L
  have J:v∉W:=by
    intro X
    have va:v≠a:=fun h=>G.no _ (h ▸ P)
    have vb:v≠b:=fun h=>G.no _ (h ▸ Q)
    exact (C.sharp D N X va vb).2 ⟨P,Q⟩
  have M:=I W C.inside (card_lt_card ⟨C.inside,fun H=>J (H V)⟩)
  obtain ⟨g,R⟩:=I (other W U a b) C.rest (C.drop E)
  have T:=fun g=>C.oppose D N M L (g:=g)
  have V₁:=reassign (a:=a) (mem_insert_self ..) N R T
  have V₂:=reassign (a:=b) (mem_insert_of_mem (mem_insert_self ..)) N.symm R
    (fun g H=>(T g H).symm)
  obtain ⟨f,F⟩:=M
  exact C.spread N E F (C.narrow D C.left (G.no _) E V₁)
    (C.narrow D C.right (fun e=>E (G.sym e)) (G.no _) V₂)

theorem four (D:Bound G U 4) (S:Sparse G U):Four G U:=by
  induction U using WellFounded.induction (measure (Finset.card (α:=α))).wf with
  | h U ih=>
    by_contra L
    exact finish D S L (fun W H V=>ih W V (D.mono H) (S.mono H))

end
end Torus.Duplex.Dusk
