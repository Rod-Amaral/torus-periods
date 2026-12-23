import TorusFiveArborOrbitRayDiscard

namespace Torus.Near
open ArcGap Finset Tall Average TangentProof
open scoped Classical
variable {p q a b k d m n r s j l : ℕ} [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "M" => ZMod m
local notation "Q" => ZMod (q^a)
variable {S:Finset (XY p)}
variable {V U:Finset I}

variable [NeZero m]
variable {A:ZMod m→Finset (XY p)} {x y:ZMod m}

omit [Fintype I] in
theorem Atlas.capture (T:Atlas m p d f A) (D:separation m p d)
    (H:Arc S) (L:S.card≤p+1) (U:p+1≤S.card+(d+8*m))
    (V:∀u∈S,∃c:M,u∈A c):
    ∃c:M,S⊆A c:=by
  by_contra! h
  have E:S⊆univ.biUnion (fun c:M=>A c∩S):=by
    intro w W
    obtain ⟨c,G⟩:=V w W
    exact mem_biUnion.mpr ⟨c,mem_univ _,mem_inter.mpr ⟨G,W⟩⟩
  have B (k:ℕ) (g:∀c:M,(A c∩S).card≤k):S.card≤m*k:=by
    apply (card_le_card E).trans
    apply card_biUnion_le.trans
    have :=sum_le_card_nsmul univ (fun c:M=>(A c∩S).card) k (fun c _=>g c)
    rwa [card_univ,ZMod.card,smul_eq_mul] at this
  have Y:=D.small
  have X₀:=D.1
  rcases D.2 with J|J
  · have R:=B (2*(d+8*m)+4) (by
      intro c
      have W:=(T.closed c).overlap (by omega) H L (by omega) (h c)
      omega)
    omega
  obtain ⟨W,C₁,C₂⟩:=linear_fit _ J _ H L U
  have R:=B 4 (by
    intro c
    have Z:A c≠W:=fun e=>h c (e.symm ▸ C₁)
    have G:=T.many c
    have :=card_le_card C₁
    exact (card_le_card (inter_subset_inter (Subset.refl _) C₁)).trans
      ((T.closed c).four C₂ (d:=d+8*m) (by omega) (by omega) J Z))
  omega

theorem Multi.captured (h:Multi m n p d f) (T:Atlas m p d f A) (D:separation m p d)
    (Z:m*(p+1)≤U.card+(d+8*m)) {z:ℤ} (same:Fixed f U z) (i:I) (c:M):
    ∃s:M,∀j∈beam U f z i c,projection p f j∈A s:=by
  let V:=beam U f z i c
  have small (e:M):=h.section (incline U f z c e) (tilt f U z same c e)
  have size:=lost_multi (p:=p) U (fun j=>base m f j-c*step m f z j)
    Z (fun e=>(small e).1) (base m f i-c*step m f z i)
  change p+1≤V.card+(d+8*m) at size
  have Y:=D.small
  have :=NeZero.pos m
  have g:V.card≤p+1:=(small _).1
  obtain ⟨arc,e⟩:=(small (base m f i-c*step m f z i)).2 (show 3≤V.card by omega)
  change (V.image (projection p f)).card=V.card at e
  change Arc (V.image (projection p f)) at arc
  obtain ⟨s,R⟩:=T.capture D arc (by omega) (by omega) (by
    intro w W
    obtain ⟨j,_,rfl⟩:=mem_image.mp W
    exact ⟨_,T.maps j⟩)
  exact ⟨s,fun j H=>R (mem_image.mpr ⟨j,H,rfl⟩)⟩

end Torus.Near
