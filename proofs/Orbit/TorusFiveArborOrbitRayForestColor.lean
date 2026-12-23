import TorusFiveArborOrbitRayForestGreedy
namespace Torus.Duplex.Forest
open Finset
open scoped Classical
noncomputable section
variable {α β ι:Type} {n m k h d r a b:ℕ}

variable {G:Route α h} {s:Time α h} {x y:α} {i j:Fin h} {I J:Finset (Fin h)}

open Dusk
variable {t l:ℕ} [Fintype α] {f:Sample α h t}

omit [Fintype α] in
theorem first (L:¬blank G n f x):∃i,chosen G (f i) n x univ:=by
  by_contra! R
  exact L R

theorem merge {g:α → Fin (r+2)} (V:Proper (graph G) (rest G n f) g):
    ∃p:α → (Fin t ⊕ Fin (r+2)),Proper (graph G) univ p:=by
  let p:=fun x=>if H:blank G n f x then (Sum.inr (g x):Fin t ⊕ Fin (r+2))
    else Sum.inl (first H).choose
  refine ⟨p,?_⟩
  intro x _ y _ E
  by_cases X:blank G n f x <;> by_cases Y:blank G n f y <;> simp only [p,X,Y,↓reduceDIte,
    ne_eq,Sum.inr.injEq,Sum.inl.injEq,reduceCtorEq,not_false_eq_true]
  · exact V x (member.mpr X) y (member.mpr Y) E
  intro L
  have B:=(first X).choose_spec
  have C:=(first Y).choose_spec
  rw [L] at B
  obtain ⟨_,i,rfl⟩:=E
  exact conflict B C

variable [DecidableEq α] [NeZero h]

theorem Rate.color (Z:Rate h b a t) (X:Clean G (steps (b+1)+1))
    (Q:Fintype.card α<2^l) (B:h+l≤t*r) (C:a*t+(r+2)≤k):
    ∃p:α → Fin k,Proper (graph G) univ p:=by
  obtain ⟨f,J⟩:=Z.exists' X Q B
  obtain ⟨g,V⟩:=greedy (low J)
  obtain ⟨p,L⟩:=merge V
  obtain ⟨σ⟩:=(Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (a*t) ⊕ Fin (r+2))≤Fintype.card (Fin k) by simpa using C))
  exact ⟨σ ∘ p,fun x H y W E=>σ.injective.ne (L x H y W E)⟩

end
end Torus.Duplex.Forest
