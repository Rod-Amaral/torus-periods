import TorusFiveArborOrbitRayDriftLeaf
namespace Torus.Duplex.Ridge.Drift
open Halo (price)
open Crest
open Halo (stash stash_block stash_base stash_disjoint stash_mono stash_old stash_piece Incidence flip match_three)
open Weighted Peel Mirror.Spin Strips
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]
variable {h e R s:ℕ} {U V:Finset (ZMod q)} {X Y:ZMod q→ZMod q} {W:Finset (Fin t)}


theorem moving (G:Rate q R) (xy:x≠y)
    (L:q<(live F x P).card+(live F y P).card) (A:¬Still F x P)
    (W:∀i∈live F x P,F.Here i x b P.val):
    paid F x y (live F x P) (live F y P) R q:=by
  have big:=G.old
  have odd:2<q:=by omega
  have Y:=limit (F:=F) (P:=P) (x:=y) odd
  obtain ⟨i,I,M⟩:∃i∈live F x P,F.Moves i x b:=by
    by_contra! h
    exact A (fun i J=>⟨W i J,h i J⟩)
  have B:(live F x P).card≤2:=by
    by_contra! Z;exact quiet odd Z I M
  by_cases X:(live F x P).card=1
  · have S:Single F x y P i:=⟨big,xy,X,by omega,W i I,M⟩
    exact singleton G S
  obtain ⟨j,J,ne⟩:=exists_mem_ne (by omega:1<(live F x P).card) i
  have S:Swap F x y P i j:=⟨odd,xy,ne.symm,by omega,by omega,I,J,M⟩
  have H:=G.bound
  by_cases Z:(live F y P).card=q
  · have C:Pair F x y P i j:=⟨S,G.big,Z⟩
    exact ⟨_,credit C,Flare.double big (by omega) (by omega) (by omega)⟩
  apply average
  intro u
  have :=two S big xy u
  have :=two S big xy.symm u
  exact Halo.single big (by omega) (by unfold amount;omega)

theorem leaf (G:Rate q R) (xy:x≠y)
    (L:∀i∈live F x P,F.Here i x b P.val)
    (S:∀i∈live F y P,F.Here i y b P.val):
    paid F x y (live F x P) (live F y P) R q:=by
  by_cases C:q<(live F x P).card+(live F y P).card
  · by_cases A:Still F x P
    · by_cases B:Still F y P
      · exact stationary G xy C A B
      exact (swap F).mpr (moving G xy.symm (by omega) B S)
    exact moving G xy C A L
  refine ⟨_,base xy,Flare.basic G.old G.lt (by omega) ?_⟩
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (le_of_not_gt C))) _

end
end Torus.Duplex.Ridge.Drift
