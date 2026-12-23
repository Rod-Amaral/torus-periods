import TorusFiveArborCopiesCost
namespace Torus.Projection.Box.Copies.Secant
open Finset Torus.Shear Rigid Torus.Pencil Torus.Tree Torus.Paired
open scoped Classical
variable {ι κ:Type} {p q a b k m n r s t d:ℕ} [Fact p.Prime]
variable {f:ι→Point} {V W U:Finset ι} {i j l:ι}
variable {x y z u v w c d:ZMod p} {A B:ZMod p→ZMod p}

theorem Scene.ceiling (H:Scene p n f V W) (N:0<n) (P:2<p) (T:Triangles p)
    (B:n≤p+3) (D:n<2*p):(common p f V W).card≤p:=by
  by_contra! R
  let C:=common p f V W
  have E:C.card≤n:=by
    simpa using H.charge_set (U:=∅) N (empty_subset _) (disjoint_empty_right _)
      (by simp)
  have G:C.card<V.card:=by rw [H.vc];omega
  obtain ⟨i,I,M⟩:=exists_mem_notMem_of_card_lt_card G
  let z:=bottom p f i
  have X:(Rigid.piece f V z).Nonempty:=⟨i,mem_filter.mpr ⟨I,rfl⟩⟩
  have F:(Rigid.piece f V z).card=p:=by
    rw [(H.left.frame P H.vc X).2,ZMod.card]
  have sub:Rigid.piece f V z⊆V:=filter_subset _ _
  have K:(V \ Rigid.piece f V z).card<C.card:=by
    rw [card_sdiff_of_subset sub,F,H.vc]
    change p*2-p<(common p f V W).card
    omega
  obtain ⟨j,J,U⟩:=exists_mem_notMem_of_card_lt_card K
  obtain ⟨J₁,l,L,Q⟩:=mem_filter.mp J
  have J₂:j∈Rigid.piece f V z:=by
    by_contra h
    exact U (mem_sdiff.mpr ⟨J₁,h⟩)
  have Z:bottom p f j=z:=(mem_filter.mp J₂).2
  have Z₁:bottom p f l=z:=Q.2.1.symm.trans Z
  obtain ⟨A,A₁⟩:=graph P H.left H.vc X
  obtain ⟨B₀,B₁⟩:=graph P H.right H.wc (z:=z) ⟨l,mem_filter.mpr ⟨L,Z₁⟩⟩
  have eq:A (first p f j)=B₀ (first p f j):=by
    rw [←A₁.lies j J₁ Z,Q.2.2,B₁.lies l L Z₁,Q.1]
  have ne:A≠B₀:=by
    intro e
    obtain ⟨x,Y,H₁,H₂,H₃⟩:=B₁.get (first p f i)
    exact M (mem_filter.mpr ⟨I,x,Y,H₁.symm,H₂.symm,
      (A₁.lies i I rfl).trans (by rw [e,H₃])⟩)
  have:=H.cost N T A₁ B₁ eq ne
  omega

#print axioms Scene.ceiling

end Torus.Projection.Box.Copies.Secant
