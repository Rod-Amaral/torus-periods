import TorusFiveArborBoxTransport
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Box
variable {C:ℕ→Type} {S:Finset ℕ} {R:(∀p,C p)→Finset ι} {L:ℕ→ι→ℕ}
variable {q:ℕ} {c g h j:∀p,C p} {x y z w:ι}
open Function

structure Product (S:Finset ℕ) (R:(∀p,C p)→Finset ι):Prop where
  fixed : ∀c g,R (patch S c g)=R g
  rect : ∀T c g x,x∈R c → x∈R g → x∈R (patch T c g)

variable (H:Atlas S R L) (D:Product S R)
include H D

theorem Atlas.stays {F:(∀p,C p)→ι} (K:∀g,F g∈R g) (U:Coherent S L F)
    (G:∀c g,F (patch S c g)=F g) (J:F c∈R g):F g=F c:=by
  have E (T:Finset ℕ) (B:T⊆S):F (patch T c g)=F c:=by
    induction T using Finset.induction_on with
    | empty=>
      have e:patch ∅ c g=c:=by funext p;simp [patch]
      rw [e]
    | @insert p T _ ih=>
      obtain ⟨P,A⟩:=insert_subset_iff.mp B
      exact H.unique p P _ (K _) (D.rect _ c g _ (K c) J)
        ((U p P _ _ (patchStep p T c g)).trans (congrArg (L p) (ih A)))
  exact (G c g).symm.trans (E S Subset.rfl)

theorem Atlas.sheet (X:x∈R c) (A:∀g,R g⊆V):
    ∃W⊆V,x∈W ∧ ∀g,(W∩R g).card=1:=by
  obtain ⟨F,E,J,U⟩:=H.transport X (show S⊆S from Subset.rfl)
  let G (g:∀p,C p):=F (patch S c g)
  have K (g):G g∈R g:=by simpa only [D.fixed,G] using J (patch S c g)
  have T:Coherent S L G:=fun p P _ _ M=>U p P _ _ (M.patchBoth _ _)
  have I (j h:∀p,C p):G (patch S j h)=G h:=by
    have e:patch S c (patch S j h)=patch S c h:=by
      funext p;by_cases P:p∈S <;> simp [patch,P]
    unfold G;rw [e]
  refine ⟨V.filter (fun y=>∃g,G g=y),filter_subset _ _,mem_filter.mpr ⟨A _ X,c,by simp only [G,patch_self,E]⟩,?_⟩
  intro g
  apply card_eq_one.mpr
  refine ⟨G g,?_⟩
  ext i
  rw [mem_inter,mem_filter,mem_singleton]
  constructor
  · rintro ⟨⟨_,h,rfl⟩,Z⟩
    exact (H.stays D K T I Z).symm
  rintro rfl
  exact ⟨⟨A _ (K g),g,rfl⟩,K g⟩

#print axioms Atlas.sheet

end Box

end Torus.Projection
