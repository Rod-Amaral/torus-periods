import TorusFiveArborBranchRayFenBound
namespace Torus.Pencil.Arbor.Depth.BranchRay.Fen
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


structure Atlas (z:ℕ→ℤ) (f:ℕ→F) (A B C:F):Prop where
  grid:Plane 1 4 14 z f
  ne:A≠B
  left:A≠C
  right:B≠C
  absent:∃D:Quorum.Poll,Quorum.Model 4 f D ∧ D.win C=0

theorem Atlas.swap (G:Atlas z f A B C):Atlas z f B A C:=⟨G.grid,G.ne.symm,G.right,G.left,G.absent⟩

theorem atlas (G:Plane 1 4 14 z f):∃A B C:F,Atlas z f A B C:=by
  obtain ⟨D,M,_⟩:=G.model
  obtain ⟨C,Q⟩:∃C:F,D.win C=0:=by
    by_contra! R
    exact R 2 (M.scale.few 0 1 2 (by decide) (by decide) (by decide)
      (Nat.pos_of_ne_zero (R _)) (Nat.pos_of_ne_zero (R _))).1
  exact ⟨C+1,C-1,C,G,(show ∀C:F,C+1≠C-1 by decide) C,by simp,by simp,D,M,Q⟩

theorem Atlas.off (G:Atlas z f A B C) (i l:F) (P:Quorum.Model 2 (localf f i l) D₀):
    D₀.win C=0:=by
  obtain ⟨D,M,U⟩:=G.absent
  obtain ⟨L,V,K⟩:=G.grid.rows
  rw [win_unique M (Quorum.Model.join (fun i=>(V i).model) K.rules)] at U
  have E:=absent_row U i
  have H:=G.grid.down i
  choose L₁ V₁ using fun l:F=>(H.down l).board
  have R:Fern.Rows 2 (child z i) (f ∘ put i) L₁:=V₁
  have Y:=Firth.limits R (H.beam (by decide)) H.low
  rw [win_unique (V i).model (Quorum.Model.join (fun l=>(R l).model) Y.rules)] at E
  rw [win_unique P (R l).model]
  exact absent_row E l

theorem Atlas.strong (G:Atlas z f A B C) (i l:F) (R:Ledger 2 (localz z i l) (localf f i l) D₀):
    0<D₀.win A:=by
  have M:=R.model.scale.mass
  rw [Braid.row _ G.ne G.left G.right,G.off i l R.model] at M
  by_contra! Z
  have Q:D₀.win B=3^2:=by omega
  have X:=(window G.grid i).bound l B
  change groupSize 3 3 (localf f i l) B<18 at X
  rw [R.model.count,Q,R.model.scale.one Q] at X
  norm_num at X

theorem Atlas.ten (G:Atlas z f A B C) (i l:F):
    10≤groupSize 3 3 (localf f i l) A:=by
  obtain ⟨D,R⟩:=((G.grid.down i).down l).board
  have K:=R.above A (G.strong i l R)
  rw [R.model.count]
  norm_num at K
  omega

theorem Atlas.outer (G:Atlas z f A B C) (i:F):30≤matrix f 4 i A:=by
  unfold matrix
  rw [sizes,sum3]
  have :=G.ten i 0;have :=G.ten i 1;have :=G.ten i 2
  unfold localf at *
  omega

theorem Atlas.fit (G:Atlas z f A B C):Fit 4 5 z f A:=by
  obtain ⟨L,E,_⟩:=G.grid.rows
  apply Fit.join G.grid.good.lip
  intro i
  have U:(L i).win A<3^3:=by
    rcases lt_or_eq_of_le ((E i).most A) with K|K
    · exact K
    have X:=E.uniform K
    rw [sizes,sum3] at X
    have W:=(window G.grid i)
    have :=W.bound 0 A;have :=W.bound 1 A;have :=W.bound 2 A
    unfold matrix at *
    norm_num at X
    omega
  apply ((E i).fit A U).raise
  intro r R x X D
  have P:Visible 3 4 f i A:=by
    apply Visible.of_common G.ne
    intro l _
    have N:0<matrix f 4 l B:=lt_of_lt_of_le (by decide) (G.swap.outer l)
    unfold matrix at N
    obtain ⟨u,W⟩:=card_pos.mp N
    exact ⟨u,mem_range.mp (mem_filter.mp W).1,(mem_filter.mp W).2⟩
  exact capped (G.grid.beam (by decide)) G.grid.low P R X D

end Torus.Pencil.Arbor.Depth.BranchRay.Fen
