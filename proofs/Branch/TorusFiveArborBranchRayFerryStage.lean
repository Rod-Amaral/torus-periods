import TorusFiveArborBranchRayFloodWide
namespace Torus.Pencil.Arbor.Depth.BranchRay.Ferry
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

structure Stage (z:ℕ→ℤ) (f:ℕ→F):Prop where
  good:Feasible 3 4 12 z
  tint:Tint 3 4 2 z f
  budget:Flow.Budget 3 3 4 3 7 z

theorem stage (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f) (i l:F):
    Stage (localz z i l) (localf f i l):=by
  have K:Flow.Budget 3 5 2 5 7 z:=Flow.root_budget H rfl
  have D:=T.down H.lip i
  exact ⟨(H.restrict i).restrict l,D.down (H.restrict i).lip l,
    (K.down H (prefix_tint T) i).down (H.restrict i) (prefix_tint D) l⟩

theorem Stage.margin (G:Stage z f) (Q:busy (matrix f 3) i A) (R:r≠0)
    (X:x<3^3) (C:f (put i x)=A):load 3 2 r (child z i) x<9:=by
  have V:=Peak.limit G.good G.tint R (i:=i) X C
  have K:=Peak.positive (M:=matrix f 3) (i:=i) (A:=A) Q R
  norm_num only [Nat.reducePow,Nat.reduceAdd] at V ⊢
  omega

theorem Stage.silent (G:Stage z f)
    (Q:busy (matrix f 3) i A) (S:Solid 3 2 ((f ∘ put i) ∘ put l) A)
    (V:¬Solid 3 3 (f ∘ put i) A):Silent 3 1 3 (localz z i l):=by
  have H:=G.good.restrict i
  have U:=Flood.first G.good G.tint Q S V
  have W:=quiet_prefix (H.restrict l).lip U
  have Y:Beyond 3 2 (f ∘ put i) l A:=by
    unfold Solid at V
    push Not at V
    obtain ⟨x,X,E⟩:=V
    obtain ⟨o,w,Z,rfl⟩:=breakdown X
    exact ⟨o,fun M=>by subst o;exact E (S _ Z),w,Z,E⟩
  have O:OpenLevels 3 2 1 3 (child z i) (f ∘ put i) A:=by
    intro d J K
    obtain rfl:d=2:=by omega
    exact ⟨1,one_ne_zero,fun _ X C=>G.margin Q one_ne_zero X C⟩
  have L:=O.step H (G.tint.down G.good.lip i) Y
  apply spareChain (H.restrict l)
  intro d K
  by_cases J:d=0
  · subst d
    refine ⟨1,one_ne_zero,fun x X=>?_⟩
    rw [W _ X 1 (mem_units.mpr one_ne_zero)]
    decide
  exact (L _ (by omega) K).fill S

theorem Stage.gain (G:Stage z f)
    (Q:busy (matrix f 3) i A) (S:Solid 3 2 ((f ∘ put i) ∘ put l) A)
    (V:¬Solid 3 3 (f ∘ put i) A):
    Gain 2 3 (localz z i l) (localf f i l) A:=by
  have D:=G.silent Q S V
  have H:=(G.good.restrict i).restrict l
  exact ⟨fun x X _ y Y _=>D.decide_more (by decide) H 0 x X y Y (by simp),
    fun o=>⟨fun x X _ y Y _=>(D.down H.lip o).decide_more
      (by decide) (H.restrict o) 0 x X y Y (by simp),fun _=>trivial⟩⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Ferry
