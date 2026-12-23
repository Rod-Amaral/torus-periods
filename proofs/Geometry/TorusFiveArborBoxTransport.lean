import TorusFiveArborBoxSquare
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Box
variable {C:ℕ→Type} {S:Finset ℕ} {R:(∀p,C p)→Finset ι} {L:ℕ→ι→ℕ}
variable {q:ℕ} {c g h j:∀p,C p} {x y z w:ι}
open Function

def patch (T:Finset ℕ) (c g:∀p,C p):∀p,C p:=fun p=>if p∈T then g p else c p

theorem Move.patchBoth (M:Move p g h) (T:Finset ℕ) (c:∀p,C p):
    Move p (patch T c g) (patch T c h):=by
  intro q e
  simp only [patch,M _ e]

theorem patchStep (p:ℕ) (T:Finset ℕ) (c g:∀p,C p):
    Move p (patch T c g) (patch (insert p T) c g):=by
  intro q e
  simp [patch,e]

theorem patch_self (T:Finset ℕ) (c:∀p,C p):patch T c c=c:=by
  funext p;simp [patch]

def Coherent (S:Finset ℕ) (L:ℕ→ι→ℕ) (F:(∀p,C p)→ι):Prop:=
  ∀p∈S,∀g h,Move p g h → L p (F h)=L p (F g)

variable {T:Finset ℕ} (H:Atlas S R L)
include H

theorem Atlas.transport (X:x∈R c) (D:T ⊆ S) :
    ∃F:(∀p,C p)→ι,F c=x ∧ (∀g,F g∈R (patch T c g)) ∧ Coherent S L F:=by
  induction T using Finset.induction_on with
  | empty=>
    refine ⟨fun _=>x,rfl,?_,fun _ _ _ _ _=>rfl⟩
    intro g
    have e:patch ∅ c g=c:=by funext p;simp [patch]
    rwa [e]
  | @insert p T _ ih=>
    obtain ⟨P,B⟩:=insert_subset_iff.mp D
    obtain ⟨G,E,J,U⟩:=ih B
    choose F K W using fun g=>H.reach P (patchStep p T c g) (J g)
    refine ⟨F,?_,K,?_⟩
    · have Rr:=K c
      rw [patch_self] at Rr
      exact H.unique p P c Rr X (by rw [W,E])
    intro q Q g h M
    by_cases ne:q=p
    · subst q
      rw [W,W,U p P g h M]
    exact H.square P Q (patchStep p T c g) (M.patchBoth T c)
      (M.patchBoth (insert p T) c) (patchStep p T c h)
      (J g) (K g) (J h) (K h) (W g) (U q Q g h M) (W h)

#print axioms Atlas.transport

end Box

end Torus.Projection
