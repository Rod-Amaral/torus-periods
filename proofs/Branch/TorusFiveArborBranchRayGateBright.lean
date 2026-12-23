import TorusFiveArborBranchRayGateAlign
namespace Torus.Pencil.Arbor.Depth.BranchRay.Gate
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
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {σ:ℕ→ℕ} {Z:ℕ→ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Firth
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ m₁ m₂ m₃:ℕ}
open Torus.Pencil.Arbor.Depth.BranchRay.Fen
open Torus.Pencil.Arbor.Depth.Shoal
open Torus.Pencil.Arbor.Depth.BranchRay.Ferry
open Torus.Pencil.Arbor.Depth.BranchRay.Forest
open Torus.Pencil.Arbor.Depth.BranchRay.Forge
open Torus.Pencil.Arbor.Depth.BranchRay.Foray
open Torus.Pencil.Arbor.Depth.BranchRay.Glen
open Torus.Pencil.Arbor.Depth.BranchRay.Moment
open Torus.Pencil.Arbor.Depth.BranchRay.Glass
open Torus.Pencil.Arbor.Depth.Confluence

theorem Fork.cost (G:Fork z f i l h A r) (Q:α≠0)
    (X:x<3^4) (D:f (put i x)=A):3*load 4 3 α (child z i) x≤matrix f 4 l A+39:=by
  let B:=A+α*(l-i)
  have N:A≠B:=by
    simp [B,mul_ne_zero Q (sub_ne_zero.mpr G.il.symm)]
  obtain ⟨C,V,E⟩:=Torus.Pencil.Trio.other N
  have P:=Peak.limit G.grid.good G.grid.tint Q X D
  rw [rays_ext _ G.il G.ih G.lh] at P
  have :=G.cap E.symm
  have :=total f 4 l N E.symm V.symm
  unfold B at *
  norm_num only [Nat.reducePow,Nat.reduceAdd] at *
  omega

theorem Fork.bright (G:Fork z f i l h A r) (E:Tight z f i l A):
    ∃o B:F,Bright (child z i) (f ∘ put i) o A B r:=by
  obtain ⟨u,T⟩:=E
  obtain ⟨o,S⟩:=G.left
  unfold Close at T
  have :=G.count
  obtain ⟨B,K⟩:=rebase_count G.grid.good.lip (agree_digit G.grid.tint A)
    (i:=i) (B:=u) (by omega)
  rw [K] at T
  refine ⟨o,B,G.grid.down i,S,T.1,T.2.1,?_,less G.grid.good.lip G.quiet (by decide) i⟩
  intro q Q x X D
  have :=G.cost Q X D
  unfold matrix at *
  omega

theorem Bright.card (G:Bright z f i A B r):63≤groupSize 3 4 f A:=
  mass63 G.grid G.core

theorem Bright.loose (G:Bright z f i A B r):Roomy 4 3 21 z f A:=by
  intro q Q x X D
  have :=G.light q Q x X D
  have :=G.low
  omega

theorem mark_le (f:ℕ→F) (A B j:F) (z:ℕ→ℤ):
    matrix (mark 3 z f A B) 3 j 0≤matrix f 3 j A:=by
  unfold matrix groupSize
  apply card_le_card
  intro x X
  obtain ⟨Y,T⟩:=mem_filter.mp X
  exact mem_filter.mpr ⟨Y,((Confluence.marked _ _ _ _ _ _).mp T).1⟩

theorem same_part (G:Bright z f i A B r) (J:l≠h)
    (X:matrix (mark 3 z f A B) 3 l 0<matrix f 3 l A):
    groupSize 3 4 f A+3*matrix (mark 3 z f A B) 3 h 0≤
      groupSize 3 4 (mark 3 z f A B) 0+65:=by
  have Y:∃x<3^3,f (put l x)=A ∧ tint 3 3 z (put l x)≠B:=by
    by_contra! L
    rw [part_count,fullstripe] at X
    · exact lt_irrefl _ X
    intro w W
    obtain ⟨y,Y,rfl⟩:=mem_image.mp W
    exact L _ (mem_range.mp (mem_filter.mp Y).1) (mem_filter.mp Y).2
  obtain ⟨x,X₀,D,E⟩:=Y
  let C:=tint 3 3 z (put l x)
  let q:=(B-C)/(h-l)
  have Q:q≠0:=div_ne_zero (sub_ne_zero.mpr E.symm) (sub_ne_zero.mpr J.symm)
  obtain ⟨w,W,L⟩:=Torus.Pencil.Trio.other J
  have K:=stripe_cost (agree_digit G.grid.tint A) (i:=l) X₀ D (rfl:C=C) q
  rw [rays_ext _ J L.symm W.symm,show C+q*(h-l)=B by
    rw [show q*(h-l)=B-C from div_mul_cancel₀ _ (sub_ne_zero.mpr J.symm)]
    ring] at K
  rw [part_count]
  have :=G.light q Q _ (put_lt l X₀) D
  norm_num only [Nat.reduceAdd] at K
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Gate
