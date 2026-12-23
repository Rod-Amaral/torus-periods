import TorusFiveArborTiltEvery
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Box
variable {C:ℕ→Type} {S:Finset ℕ} {R:(∀p,C p)→Finset ι} {L:ℕ→ι→ℕ}
variable {q:ℕ} {c g h j:∀p,C p} {x y z w:ι}
open Function

def Move (p:ℕ) (g h:∀p,C p):Prop:=∀q,q≠p → g q=h q

theorem Move.symm (M:Move p g h):Move p h g:=fun q e=>(M q e).symm

theorem Move.toUpdate (M:Move p g h):update g p (h p)=h:=by
  funext q
  by_cases e:q=p
  · subst q;exact update_self _ _ _
  rw [update_of_ne e,M q e]

theorem Move.both (M:Move p g h) (q:ℕ) (v:C q):
    Move p (update g q v) (update h q v):=by
  intro r e
  by_cases E:r=q
  · subst r;simp
  rw [update_of_ne E,update_of_ne E,M _ e]

theorem moving (g:∀p,C p) (p:ℕ) (v:C p):Move p g (update g p v):=
  fun _ e=>(update_of_ne e _ _).symm

structure Atlas (S:Finset ℕ) (R:(∀p,C p)→Finset ι) (L:ℕ→ι→ℕ):Prop where
  size : ∀g h,(R g).card=(R h).card
  unique : ∀p∈S,∀g,Set.InjOn (L p) ↑(R g)
  switch : ∀p∈S,∀(a b:C p) (t:ℕ),∃d:C p,∀(g:∀p,C p) (x:ι),
    x∈R (update g p d) ↔ if L p x=t then x∈R (update g p b) else x∈R (update g p a)

variable (H:Atlas S R L)
include H

theorem Atlas.reach (P:p∈S) (M:Move p g h) (X:x∈R g):
    ∃y∈R h,L p y=L p x:=by
  by_contra! no
  obtain ⟨d,E⟩:=H.switch p P (g p) (h p) (L p x)
  have F (i):i∈R (update g p d) ↔ if L p i=L p x then i∈R h else i∈R g:=by
    rw [E,M.toUpdate,update_eq_self]
  have sub:R (update g p d) ⊆ R g:=by
    intro i hi
    rw [F] at hi
    split at hi
    · exact (no i hi (by assumption)).elim
    exact hi
  have K:=eq_of_subset_of_card_le sub (H.size _ _).le
  have D: x∈R (update g p d):=K.symm ▸ X
  rw [F,ite_eq_left rfl] at D
  exact no x D rfl

#print axioms Atlas.reach

end Box

end Torus.Projection
