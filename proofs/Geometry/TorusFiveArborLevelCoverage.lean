import TorusFiveArborLevelTie
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

variable {T:ZMod p→ZMod p→Prop} {R:ZMod p→Prop}

/-- In a parent with a single retained color, the alternative majority
    occurs in every child. We can either stop at a constant child or
    continue to a child with the same majority and a single retained color. -/
theorem coverage (P:Poll p a f T)
    (v:Tint p (a+1) d z f) (H:Feasible p (a+1) n z)
    (up:∀i B,T i B → Beyond p a f i B → R B) (single:Solo R U)
    (Y:Majority p (a+1) f V):
    (∀i:F,Present p a (f ∘ put i) V) ∧
      ((∃j:F,Solid p a (f ∘ put j) V) ∨
       ∃j:F,Moves p a (f ∘ put j) ∧ Solo (T j) U ∧ Majority p a (f ∘ put j) V):=by
  by_cases all:∀u:F,Moves p a (f ∘ put u) → Solo (T u) U
  case neg=>
    unfold Solo at all
    push Not at all
    obtain ⟨i,M,W,e,ne⟩:=all
    have B:¬Beyond p a f i W:=fun w=>ne (single _ (up _ _ e w))
    have L:W=V:=(blockedAll B ((P.vote i M).here _ e)).unique Y
    subst W
    unfold Beyond at B
    push Not at B
    have K (j:F) (ji:j≠i):Solid p a (f ∘ put j) V:=fun x hx=>B j ji x hx
    refine ⟨?_,.inl ⟨i+1,K _ (by simp)⟩⟩
    intro j
    by_cases q:j=i
    · subst j;exact (P.vote i M).here _ e
    exact (K j q).many.present
  obtain ⟨i,M⟩:=P.some_move
  obtain ⟨B,ne,Z⟩:=(P.vote i M).only U (all i M)
  by_cases every:∀u:F,Moves p a (f ∘ put u)
  · have common (j:F):Present p a (f ∘ put j) U:=by
      obtain ⟨W,w⟩:=(P.vote j (every j)).any
      rw [←all j (every j) _ w]
      exact (P.vote j (every j)).here _ w
    have maj (j:F):Majority p a (f ∘ put j) B:=by
      obtain ⟨C,m,c⟩:=(P.vote j (every j)).only U (all _ (every j))
      rwa [v.agree_heavy H common c Z m ne] at c
    have E:=Y.unique (all_majority maj)
    subst V
    exact ⟨fun j=>(maj _).present,.inr ⟨i,M,all _ M,Z⟩⟩
  obtain ⟨j,F₀⟩:=not_forall.mp every
  have K:=fixedIf F₀
  have E:=P.agrees i U M (all _ M) B Z j _ K
  have maj (l:F):Majority p a (f ∘ put l) B:=by
    by_cases L:Moves p a (f ∘ put l)
    · obtain ⟨C,_,W⟩:=(P.vote l L).only U (all _ L)
      rw [P.agrees l U L (all _ L) C W j _ K,←E] at W
      exact W
    have same:=fixedIf L
    rw [P.agrees i U M (all _ M) B Z l _ same]
    exact same.many
  have q:=Y.unique (all_majority maj)
  subst V
  exact ⟨fun j=>(maj _).present,.inl ⟨j,by rw [E];exact K⟩⟩

#print axioms coverage

end Depth

end Torus.Pencil.Arbor
