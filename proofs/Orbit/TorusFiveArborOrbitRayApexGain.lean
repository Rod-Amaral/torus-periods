import TorusFiveArborOrbitRayApex
namespace Torus.Duplex.Ridge.Apex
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


theorem limit (F:Board q a (b+1) t) (y:ZMod 2) (P:ZMod (q^b)) (i j:Fin t)
    (h:ℤ):(owned F y P i j h).card≤2:=by
  let T:=rest F y P i j
  let V:=owned F y P i j h
  by_cases E:V.Nonempty
  · obtain ⟨l,L,G⟩:=exists_min_image V (level F y P i j) E
    apply le_trans _ (smallCell (F:=F) (y:=y) (T:=T) (l:=l))
    apply card_le_card
    intro m M
    have H:=down (G m M) (mem_filter.mp M).2
    exact mem_filter.mpr ⟨(mem_filter.mp M).1,H.symm.trans (mem_filter.mp L).2⟩
  change V.card≤2
  rw [not_nonempty_iff_eq_empty.mp E]
  simp

theorem active (S:Pair F x y P i j):((still F x y i)ᶜ).Nonempty:=by
  obtain ⟨u,v,N⟩:=S.turn
  by_contra Z
  have H (w:ZMod q):w∈still F x y i:=by
    by_contra U
    exact Z ⟨w,mem_compl.mpr U⟩
  exact N ((mem_filter.mp (H u)).2.trans (mem_filter.mp (H v)).2.symm)

theorem gain (S:Pair F x y P i j) (u:ZMod q):q-6≤(extras F y P i j u).card:=by
  obtain ⟨w,W⟩:=active S
  let A:=fun k=>owned F y P i j (F.h (k,x,w))
  have C:rest F y P i j⊆extras F y P i j u ∪ (A i ∪ A j):=by
    intro l I
    by_cases U:u∈blocked F y i j l
    · obtain ⟨k,K,v,E⟩:=(mem_filter.mp U).2
      apply mem_union_right
      rcases K with rfl|rfl
      · exact mem_union_left _ (force S I (.inl rfl) (.inr rfl) S.ne W E)
      exact mem_union_right _ (force S I (.inr rfl) (.inl rfl) S.ne.symm W E)
    exact mem_union_left _ (mem_filter.mpr ⟨I,U⟩)
  have D:=(card_le_card C).trans (card_union_le _ _)
  have B:(A i ∪ A j).card≤2+2:=(card_union_le _ _).trans
    (Nat.add_le_add (limit _ _ _ _ _ _) (limit _ _ _ _ _ _))
  have :=S.size
  omega

theorem exchange (S:Pair F x y P i j):
    5*q-6≤(stash F x (live F x P)).card+(stash F y (live F y P)).card:=by
  have H:=S.big
  have B:=Drift.benefit S 0
  have E:Drift.rot F 0=F:=by cases F; simp [Drift.rot,Drift.move]
  rw [E] at B
  have D:=gain S 0
  have A:=(S.price (by omega) S.xy).trans (Halo.more F x P)
  omega

end
end Torus.Duplex.Ridge.Apex
