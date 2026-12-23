import TorusFiveArborBranchRayFirthBeam
namespace Torus.Pencil.Arbor.Depth.BranchRay.Firth
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
open Torus.Pencil.Arbor.Depth.Trine
open Torus.Pencil.Arbor.Depth.Halves
variable {p s : ℕ} [Fact p.Prime] {U : Finset ℕ}
open Torus.Pencil.Arbor.Depth.Sector
variable {w w' q' : ℕ}
variable {e h h' o:ZMod 3}
open Torus.Pencil.Arbor.Depth.Canopy
open Torus.PrimeBudget
variable {R : ℕ}
variable {u₁ u₂ : ℕ}
open Torus.Pencil.Arbor.Depth.Quorum
open Torus.Pencil.Arbor.Depth.Chord
variable {l' C U₀ V₀:F} {N J₀ M M₀ b' x' y':ℕ}
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 5000
variable {V:Finset ℕ}
variable {L:F→Quorum.Poll} {D₀:Quorum.Poll}
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
open Torus.Pencil.Arbor.Depth.BranchRay.Zebra
variable {M₁:F→F→ℕ}
open Torus.Chain.Canopy.Last
open Torus.Pencil.Arbor.Depth.BranchRay.Fern
open Torus.Pencil.Arbor.Depth.BranchRay.Thicket
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.Jetty
variable {κ:F→F}
open Torus.Pencil.Arbor.Depth.BranchRay.Frost
open Torus.Pencil.Arbor.Depth.BranchRay.Floe
open Torus.Pencil.Arbor.Depth.BranchRay.Ice
open Torus.Pencil.Arbor.Depth.BranchRay.Rime
variable {u₀ v₀:ℤ} {I J O α β γ:F}
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Porch
variable {h₀ h₁:F}
open Torus.Pencil.Arbor.Depth.BranchRay.Frostline

theorem packed (H:Beam (a+2) d z) (P:Strong a d z f i A) (Q:Strong a d z f l B)
    (J:i≠h) (K:l≠h) (R:(q:F)≠0)
    (X:Mark a (f ∘ put i) A 1 x) (Y:Mark a (f ∘ put l) B 1 y) (T:t<3^(a+1))
    (V:Chord.Near (a+1) d q z (put h t) (put i x))
    (W:Chord.Near (a+1) d q z (put h t) (put l y)):
    (3:ℤ)^(a+1)∣(put l y:ℤ)-put i x:=by
  by_contra I
  obtain ⟨b,B₁,Z,D₁,E₁⟩:=P.pair X q
  obtain ⟨c,C₁,M₁,D₂,E₂⟩:=Q.pair Y q
  let L₁:Finset ℕ:={put i x,put i b,put l y,put l c}
  have E:L₁.card≤3:=by
    apply H.slots (U:=L₁) (put_lt h T) R
    intro w W₁
    simp only [L₁,mem_insert,mem_singleton] at W₁
    rcases W₁ with rfl|rfl|rfl|rfl
    · exact ⟨put_lt i X.1,exact_edge J _ _,V⟩
    · exact ⟨put_lt i B₁,exact_edge J _ _,V.follow E₁⟩
    · exact ⟨put_lt l Y.1,exact_edge K _ _,W⟩
    exact ⟨put_lt l C₁,exact_edge K _ _,W.follow E₂⟩
  have A₁:put i x≠put i b:=fun D=>Z (put_injective i D.symm)
  have D:put l y≠put l c:=fun L=>M₁ (put_injective l L.symm)
  have A₂:put i x≠put l y:=by intro L;apply I;rw [L];simp
  have A₃:put i x≠put l c:=by intro L;apply I;rw [L,←neg_sub,dvd_neg];exact D₂
  have A₄:put i b≠put l y:=by intro L;apply I;rw [←L];exact D₁
  have A₅:put i b≠put l c:=by
    intro L
    rw [←L] at D₂
    exact I (by simpa only [sub_sub_sub_cancel_left] using dvd_sub D₁ D₂)
  simp [L₁,A₁,A₂,A₃,A₄,A₅,D] at E

theorem separated (G:Strong a d z f l B) (H:Beam (a+2) d z)
    (I:i≠l) (R:r≠0) (X:x<3^(a+1)):Fern.Separated a d z f i l B r x 1:=by
  intro q D y Y t T V W
  exact one_less (packed H G G I.symm I.symm (D.trans_ne R) T Y X W V)

theorem apart (H:Beam (a+2) d z)
    (P:Strong a d z f l B) (Q:Strong a d z f h C)
    (I:i≠l) (J:i≠h) (K:l≠h) (R:r≠0) (X:x<3^(a+1))
    (L:Image a d z f i l B r x 1 N U) (O:Image a d z f i h C r x 1 M V):
    Disjoint U V:=by
  apply disjoint_left.mpr
  intro q D E
  obtain ⟨y,Y,W⟩:=L.2.2 _ D
  obtain ⟨t,T,S⟩:=O.2.2 _ E
  have B₁:=packed H P Q I.symm J.symm ((mem_filter.mp (L.1 D)).2.trans_ne R) Y T X W S
  exact K (same_put B₁).symm

theorem outer (H:Beam (a+2) d z)
    (P:Strong a d z f i A) (Q:Strong a d z f l B)
    (I:i≠l) (J:i≠h) (K:l≠h) (R:r≠0) (X:Mark a (f ∘ put i) A 1 x)
    (L:Image a d z f i l B r x 1 N U) (O:Image a d z f i h C r x j M V):
    N+M≤3^a:=by
  have D:Disjoint U V:=by
    apply disjoint_left.mpr
    intro q D E
    obtain ⟨y,Y,W⟩:=L.2.2 _ D
    obtain ⟨t,T,S⟩:=O.2.2 _ E
    have B₁:=packed H P Q J K ((mem_filter.mp (L.1 D)).2.trans_ne R) X Y T.1 S.flip
      (S.flip.follow W)
    exact I (same_put B₁).symm
  rw [←L.2.1,←O.2.1,←card_union_of_disjoint D,←Chord.rays_card a r]
  exact card_le_card (union_subset L.1 O.1)

theorem second (H:Beam (a+2) d z) (T:Tint 3 (a+2) d z f)
    (P:Strong a d z f l B) (Q:Strong a d z f h C)
    (I:i≠l) (J:i≠h) (K:l≠h) (O:A≠B) (Y:A≠C) (Z:B≠C)
    (X:Mark a (f ∘ put i) A s x)
    (W:Quorum.Pack a (f ∘ put l) B 1 N) (D:Quorum.Pack a (f ∘ put h) C 1 M):
    N+M≤3^a:=by
  obtain ⟨r,R,E,F₁⟩:=Lens.different3 i l h A B C I.symm J.symm K O Y.symm Z.symm
  obtain ⟨U,L⟩:=Fern.project T (separated P H I R X.1) I E X W
  obtain ⟨V,S⟩:=Fern.project T (separated Q H J R X.1) J F₁ X D
  rw [←L.2.1,←S.2.1,←card_union_of_disjoint (apart H P Q I J K R X.1 L S),←Chord.rays_card a r]
  exact card_le_card (union_subset L.1 S.1)
end Torus.Pencil.Arbor.Depth.BranchRay.Firth
