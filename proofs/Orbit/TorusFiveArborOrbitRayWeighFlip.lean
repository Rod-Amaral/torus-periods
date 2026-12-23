import TorusFiveArborOrbitRayWeighLocked
namespace Torus.Duplex.Ridge.Weighted
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]


structure Swap (F:Board q a (b+1) t) (x y:ZMod 2) (P:ZMod (q^b))
    (i j:Fin t):Prop where
  odd:2<q
  xy:x≠y
  ne:i≠j
  low:(live F x P).card=2
  high:4≤(live F y P).card
  left:i∈live F x P
  right:j∈live F x P
  turn:F.Moves i x b

theorem Swap.here (S:Swap F x y P i j) (V:k=i ∨ k=j):F.Here k x b P.val:=
  joined S.odd S.low.ge (V.elim (fun h=>h.symm ▸ S.left) (fun h=>h.symm ▸ S.right))

theorem Swap.turns (S:Swap F x y P i j) (V:k=i ∨ k=j):F.Moves k x b:=by
  rcases V with rfl|rfl
  · exact S.turn
  by_contra Z
  unfold Board.Moves at Z;push Not at Z
  have C:=(F.sheet univ x).split S.odd (mem_univ k) (mem_univ i) S.ne.symm
  obtain ⟨u,v,N⟩:=S.turn
  exact N (C.calm (S.here (.inr rfl)) (S.here (.inl rfl)) Z u v)

theorem Swap.other (S:Swap F x y P i j) (V:k=i ∨ k=j):F.Here k y b P.val:=
  F.crossing S.odd (Nat.lt_succ_self b) S.xy (S.here V) (S.turns V)
    ((by decide:3≤4).trans S.high) (fun _ J=>joined S.odd ((by decide:2≤4).trans S.high) J)

theorem Swap.same (S:Swap F x y P i j) (V:k=i ∨ k=j) (u v:ZMod q):
    tail F y k u=tail F y k v:=
  Classical.byContradiction (fun Z=>quiet S.odd ((by decide:3≤4).trans S.high)
    (present.mpr (S.other V 0)) ⟨u,v,Z⟩)

theorem Swap.matching (S:Swap F x y P i j) (V:k=i ∨ k=j):
    ∃v,tail F x k v=tail F y k 0:=by
  by_contra! L
  refine locked S.odd S.xy (i:=k) ?_ S.low.le S.high
  exact ⟨S.other V,S.here V,fun u v e=>L v (e.symm.trans (S.same V u 0)),S.turns V⟩

end
end Torus.Duplex.Ridge.Weighted
