import TorusFiveArborBranchRayFirthPack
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

theorem avoid (H:Beam (a+2) d z)
    (I:i≠l) (R:r≠0) (X:x<3^(a+1))
    (L:Image a d z f i l B r x 1 N U) (E:q∈U) (Y:y<3^(a+1)):
    ¬partner 3 (a+1) d q (child z i) x y:=by
  obtain ⟨w,W,D⟩:=L.2.2 _ E
  have K:Reciprocal.Block 3 1 (a+1) (put i) z (child z i):=
    (Reciprocal.Block.same 3 (a+1) (child z i)).prepend H.lip
  have B:=exact_edge I.symm w x
  have U₁:=((mem_filter.mp (L.1 E)).2.trans_ne R)
  obtain ⟨t,_,C,V⟩:=Sector.extend B (one_digit rfl (BranchRay.trim D (by omega)))
    (by omega:0<a+2)
  have D₁:=Sector.precise B D (BranchRay.trim V (by omega))
  intro P
  have V₁:Beam (1+(a+1)) d z:=by rwa [show 1+(a+1)=a+2 by omega]
  have A:partner 3 (1+(a+1)) d t z (put i x) (put l w):=by
    rw [show 1+(a+1)=a+2 by omega]
    exact ⟨fun G=>B.2 (by rw [G,sub_self];simp),V⟩
  have L₁:=V₁.unique (K.bound x X) (C.trans_ne U₁) (K.bound y Y)
    (by rw [show 1+(a+1)=a+2 by omega];exact put_lt _ W.1) (K.change X Y P D₁) A
  apply B.2
  rw [←L₁,dx,pow_one]
  exact dvd_mul_right _ _

theorem unused (H:Beam (a+2) d z)
    (I:i≠l) (J:i≠h) (R:r≠0) (X:x<3^(a+1))
    (L:Image a d z f i l B r x 1 N U) (O:Image a d z f i h C r x 1 M V)
    (D:U∪V=Chord.rays a r) (Y:y<3^(a+1)):
    wt (a+1) d r ((y:ℤ)-x) (child z i y-child z i x)=0:=by
  have E:=charged X Y d r (child z i)
  apply Nat.eq_zero_of_le_zero (E.trans (le_of_eq ?_))
  apply sum_eq_zero
  intro t T
  apply ite_eq_right
  have K:put r t∈U∪V:=by
    rw [D]
    exact mem_filter.mpr ⟨mem_range.mpr (put_lt r (mem_range.mp T)),put_cast _ _⟩
  rcases mem_union.mp K with W|W
  · exact avoid H I R X L W Y
  exact avoid H J R X O W Y

theorem silent (H:Beam (a+2) d z) (T:Tint 3 (a+2) d z f)
    (P:Strong a d z f l B) (Q:Strong a d z f h C)
    (I:i≠l) (J:i≠h) (K:l≠h) (R:r≠0) (E:B-A=r*(l-i)) (F₁:C-A=r*(h-i))
    (X:Mark a (f ∘ put i) A s x)
    (W:Quorum.Pack a (f ∘ put l) B 1 N) (D:Quorum.Pack a (f ∘ put h) C 1 M)
    (Z:N+M=3^a) (Y:y<3^(a+1)):
    wt (a+1) d r ((y:ℤ)-x) (child z i y-child z i x)=0:=by
  obtain ⟨U,L⟩:=Fern.project T (separated P H I R X.1) I E X W
  obtain ⟨V,S⟩:=Fern.project T (separated Q H J R X.1) J F₁ X D
  have B₁:U∪V=Chord.rays a r:=by
    apply eq_of_subset_of_card_le (union_subset L.1 S.1)
    rw [card_union_of_disjoint (apart H P Q I J K R X.1 L S),Chord.rays_card,L.2.1,S.2.1,Z]
  exact unused H I J R X.1 L S B₁ Y

theorem tied (H:Beam (a+2) d z) (T:Tint 3 (a+2) d z f)
    (P:Strong a d z f i A) (Q:Strong a d z f l B)
    (I:i≠l) (J:i≠h) (K:l≠h) (R:r≠0) (E:B-A=r*(l-i)) (F₁:C-A=r*(h-i))
    (W:Quorum.Pack a (f ∘ put i) A 1 N) (D:Quorum.Pack a (f ∘ put l) B 1 M)
    (Z:N+M=3^a) (x j:ℕ):Fern.Separated a d z f i h C r x j:=by
  intro q R₁ y Y t U L O
  have B₁:=silent H T P Q J.symm K.symm I R
    (by linear_combination -F₁) (by linear_combination E-F₁) U W D Z Y.1
  have V:=O.flip.follow L
  by_contra C₁
  have D₁:¬(3:ℤ)^(a+1)∣(put h y:ℤ)-put h t:=fun Z=>C₁ (one_less Z)
  have A₁:=Reciprocal.occupied (p:=3) V R₁ D₁ (by omega:a+1≤a+2)
  rw [dx,dy H.lip,wt_step,B₁,mul_zero] at A₁
  exact lt_irrefl _ A₁

theorem first (H:Beam (a+2) d z) (T:Tint 3 (a+2) d z f)
    (P:Strong a d z f i A) (Q:Strong a d z f l B)
    (I:i≠l) (J:i≠h) (K:l≠h) (O:A≠B) (Y:A≠C) (Z:B≠C)
    (W:Quorum.Pack a (f ∘ put i) A 1 N) (D:Quorum.Pack a (f ∘ put l) B 1 M)
    (L:Quorum.Pack a (f ∘ put h) C j J₀) (F₁:N+M=3^a) (U₁:0<N):M+J₀≤3^a:=by
  obtain ⟨x,X⟩:=W.point U₁
  obtain ⟨r,R,E,F₂⟩:=Lens.different3 i l h A B C I.symm J.symm K O Y.symm Z.symm
  obtain ⟨U,L₁⟩:=Fern.project T (separated Q H I R X.1) I E X D
  obtain ⟨V,S⟩:=Fern.project T (tied H T P Q I J K R E F₂ W D F₁ _ _) J F₂ X L
  exact outer H P Q I J K R X L₁ S
end Torus.Pencil.Arbor.Depth.BranchRay.Firth
