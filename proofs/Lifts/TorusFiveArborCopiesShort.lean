import TorusFiveArborCopiesMix
namespace Torus.Mirror.Spin.Exchange
open Finset Parabola
open scoped Classical
variable {p d:ℕ} [Fact p.Prime] {S T:Finset (ZMod p)} {x y z:ZMod p} {f g:ZMod p→ZMod p}
variable {A B:ZMod p→Fin d} {i j:Fin d}

theorem size (f g:ZMod p→ZMod p) (A B:ZMod p→Fin d) (i j:Fin d):
    (block f g A i ∪ block g f B j).card=(classOf f g A i).card+(classOf g f B j).card:=by
  have E:Disjoint (block f g A i) (block g f B j):=disjoint_left.mpr
    fun _ X Y=>outside X (inside Y)
  rw [card_union_of_disjoint E,block,block,card_image_of_injective _ (inj f),
    card_image_of_injective _ (inj g)]


theorem short (P:23≤p) (H:Arc (graph f)) (K:Arc (graph g))
    (L:Arc (block f g A i ∪ block g f B j))
    (X:(classOf f g A i).Nonempty) (Y:(classOf g f B j).Nonempty):
    (classOf f g A i).card+(classOf g f B j).card+2<p:=by
  by_contra! R
  let V:=block f g A i ∪ block g f B j
  obtain ⟨x,X⟩:=X
  obtain ⟨y,Y⟩:=Y
  have I:pt f x∈block f g A i:=mem_image_of_mem _ X
  have J:pt g y∈block g f B j:=mem_image_of_mem _ Y
  have Z:({pt f x,pt g y}:Finset (XY p))⊆V:=
    insert_subset_iff.mpr ⟨mem_union_left _ I,singleton_subset_iff.mpr (mem_union_right _ J)⟩
  have M:p-2≤V.card:=by unfold V;rw [size];omega
  obtain ⟨W,U,D,E⟩:=exists_subsuperset_card_eq Z (card_le_two.trans (by omega)) M
  have F:Arc W:=fun _ a _ b _ c=>L _ (D a) _ (D b) _ (D c)
  have bound {h:ZMod p→ZMod p} (A:Arc (graph h)) {z:XY p} (N:z∉graph h)
      (T:z∈W):(graph h ∩ W).card≤10:=by
    have B:=Parabola.overlap (by omega) A F (by omega) (by omega) (fun s=>N (s T))
      (fun s=>by have R:=card_le_card s;rw [Parabola.card] at R;omega)
    omega
  have G:=bound H (outside J) (U (by simp))
  have B:=bound K (outside I) (U (by simp))
  have sub:W⊆(graph f∩W)∪(graph g∩W):=by
    intro w Z
    rcases mem_union.mp (D Z) with q|q
    · exact mem_union_left _ (mem_inter.mpr ⟨inside q,Z⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨inside q,Z⟩)
  have:= (card_le_card sub).trans (card_union_le _ _)
  omega

#print axioms short

end Torus.Mirror.Spin.Exchange
