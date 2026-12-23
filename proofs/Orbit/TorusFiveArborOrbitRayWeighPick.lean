import TorusFiveArborOrbitRayWeighFlip
namespace Torus.Duplex.Ridge.Weighted
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]


theorem Swap.choose (S:Swap F x y P i j) (V:k=i ∨ k=j) (u:ZMod q):
    ∃l,(l=i ∨ l=j) ∧ tail F x l u=tail F y k 0:=by
  obtain ⟨v,R⟩:=S.matching V
  obtain ⟨d,D,_,N,C,B⟩:=(F.sheet univ x).split S.odd (mem_univ i) (mem_univ j) S.ne
  have E:b≤d:=by
    by_contra! h
    exact N 0 (digitEq (Fact.out:q.Prime).pos h ((S.here (.inl rfl) 0).trans
      (S.here (.inr rfl) 0).symm))
  rw [show d=b by omega] at B C
  have G:tail F x k v=tail F x i u ∨ tail F x k v=tail F x j u:=by
    rcases V with rfl|rfl
    · exact B v u
    exact C v u
  rcases G with g|g
  · exact ⟨i,.inl rfl,g.symm.trans R⟩
  exact ⟨j,.inr rfl,g.symm.trans R⟩

abbrev Pick (t q:ℕ):=ZMod 2→ZMod q→Fin t

structure Track (F:Board q a (b+1) t) (P:ZMod (q^b))
    (i j:Fin t) (g:Pick t q) (c:ZMod q):Prop where
  row:∀z u,g z u=i ∨ g z u=j
  rooted:∀z u r,F.Here (g z u) r b P.val
  matchAt:∀z u,tail F z (g z u) u=c

theorem Swap.trace (S:Swap F x y P i j) (V:k=i ∨ k=j):
    ∃g,Track F P i j g (tail F y k 0):=by
  have A (z:ZMod 2) (u:ZMod q):∃l,(l=i ∨ l=j) ∧ tail F z l u=tail F y k 0:=by
    rcases (by decide:∀a b c:ZMod 2,a≠b→ c=a ∨ c=b) x y z S.xy with rfl|rfl
    · exact S.choose V u
    exact ⟨k,V,S.same V u 0⟩
  choose g G Q using A
  refine ⟨g,G,?_,Q⟩
  intro z u r
  rcases (by decide:∀a b c:ZMod 2,a≠b→ c=a ∨ c=b) x y r S.xy with rfl|rfl
  · exact S.here (G z u)
  exact S.other (G z u)

end
end Torus.Duplex.Ridge.Weighted
