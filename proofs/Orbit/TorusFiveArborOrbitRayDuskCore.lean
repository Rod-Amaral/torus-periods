import TorusFiveArborOrbitRayDusk
namespace Torus.Duplex.Dusk
open Finset
open scoped Classical
noncomputable section
variable {α:Type} {U V W:Finset α} {x y v a b:α} {n k:ℕ}

variable {G:Net α} {f g:α→Hue}

theorem full (D:Bound G U 4) (L:¬Four G U)
    (I:∀W:Finset α,W⊆U → W.card<U.card → Four G W) (X:x∈U):
    (near G U x).card=4:=by
  apply le_antisymm (D _ X)
  by_contra! R
  obtain ⟨f,H⟩:=I (U.erase x) (erase_subset ..) (card_erase_lt_of_mem X)
  obtain ⟨g,G,_⟩:=paint H (card_image_le.trans_lt R)
  exact L ⟨g,G⟩

theorem pair (D:Bound G U 4) (S:Sparse G U) (L:¬Four G U)
    (I:∀W:Finset α,W⊆U → W.card<U.card → Four G W):
    ∃v∈U,∃a∈U,∃b∈U,G.edge v a ∧ G.edge v b ∧ a≠b ∧ ¬G.edge a b:=by
  have E:U.Nonempty:=by
    by_contra C
    rw [not_nonempty_iff_eq_empty.mp C] at L
    exact L ⟨fun _=>0,by simp [Proper]⟩
  obtain ⟨v,V⟩:=E
  obtain ⟨a,A,b,B,N,T⟩:=S v V _ Subset.rfl (full D L I V).ge
  obtain ⟨M,Y⟩:=neighbors.mp A
  obtain ⟨J,Z⟩:=neighbors.mp B
  exact ⟨v,V,a,M,b,J,Y,Z,N,T⟩

structure Core (G:Net α) (U W:Finset α) (a b:α):Prop where
  inside:W⊆U
  left:a∈W
  right:b∈W
  fails:¬Equal G W a b
  less:∀x∈W,x≠a → x≠b → Equal G (W.erase x) a b

theorem core (A:a∈U) (B:b∈U) (L:¬Four G U):∃W:Finset α,Core G U W a b:=by
  let T:=U.powerset.filter fun W=>a∈W ∧ b∈W ∧ ¬Equal G W a b
  have H:U∈T:=mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,A,B,fun ⟨f,F,_⟩=>L ⟨f,F⟩⟩
  obtain ⟨W,V,R⟩:=exists_min_image T Finset.card ⟨_,H⟩
  obtain ⟨M,E,Q,N⟩:=mem_filter.mp V
  have D:=mem_powerset.mp M
  refine ⟨W,D,E,Q,N,?_⟩
  intro x X P Y
  by_contra G
  exact (card_erase_lt_of_mem X).not_ge (R _ (mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset ..).trans D),mem_erase.mpr ⟨P.symm,E⟩,
      mem_erase.mpr ⟨Y.symm,Q⟩,G⟩))

theorem Core.sharp (C:Core G U W a b) (D:Bound G U 4) (N:a≠b)
    (X:x∈W) (A:x≠a) (B:x≠b):
    near G W x=near G U x ∧ ¬(G.edge x a ∧ G.edge x b):=by
  obtain ⟨f,H,R⟩:=C.less x X A B
  have M:4≤((near G W x).image f).card:=by
    by_contra! L
    obtain ⟨g,Z,Y⟩:=paint H L
    exact C.fails ⟨g,Z,by rw [Y a A.symm,Y b B.symm,R]⟩
  have K:=near_mono (G:=G) C.inside x
  have P:=(card_le_card K).trans (D _ (C.inside X))
  have V:=M.trans card_image_le
  refine ⟨eq_of_subset_of_card_le K ((D _ (C.inside X)).trans V),?_⟩
  have E:Set.InjOn f (↑(near G W x)):=
    card_image_iff.mp (le_antisymm card_image_le (P.trans M))
  exact fun T=>N (E (neighbors.mpr ⟨C.left,T.1⟩) (neighbors.mpr ⟨C.right,T.2⟩) R)

end
end Torus.Duplex.Dusk
