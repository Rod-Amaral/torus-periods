import TorusFiveArborBranchRayFenSelect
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


theorem capped (H:Beam (a+2) d z) (T:Tint 3 (a+2) d z f)
    (Q:Visible 3 (a+1) f i A) (R:r≠0) (X:x<3^(a+1)) (C:f (put i x)=A):
    load (a+1) d r (child z i) x<3^a:=by
  obtain ⟨l,E,w,W,D₁⟩:=Q r R
  have E₁:0<groupSize 3 (a+1) (f ∘ put l) (f (put l w)):=card_pos.mpr
    ⟨w,mem_filter.mpr ⟨mem_range.mpr W,show f (put l w)=f (put l w) from rfl⟩⟩
  have K:=Matrix.anchor_count T (i:=i) X C E (r:=r) (A:=A) (U₀:=f (put l w))
    (by linear_combination -D₁)
  have L₁:=H.cap (put_lt i X) R
  rw [load_step H.lip,pow_succ'] at L₁
  omega

theorem Window.settle (G:Window z f) (W:Visible 3 3 f i A)
    (Q:groupSize 3 3 (f ∘ put i) A=18):
    ∃l:F,PartialPrefix 3 3 4 (localz z i l) (localf f i l) A ∧
      ∃x<3^3,f (put i (put l x))=A ∧ 48≤need 3 3 4 (localz z i l) x:=by
  have U:=G.grid.down i
  obtain ⟨l,X,V⟩:=active U Q
  have D:Fit 1 2 (localz z i l) (localf f i l) A:=fun _ Y C _ Z B _=>V _ Y C _ Z B
  have E:=D.raise (fun _ R _ Y C=>capped (U.beam (by decide)) U.low X R Y C)
  refine ⟨l,price27 (((start G.grid).down i).down l) (U.tips.level Q l) (E.raise ?_)⟩
  intro r R x Y C
  have K:=capped (G.grid.beam (by decide)) G.grid.low W R (put_lt l Y) C
  rw [load_step U.good.lip] at K
  unfold localz
  norm_num at K ⊢
  omega

theorem Window.screen (G:Window z f) (W:Visible 3 3 f i A) (R:r≠0):
    Screened 3 3 (child z i) (f ∘ put i) A r:=by
  obtain ⟨l,E,w,Y,D⟩:=W r R
  have V:w<3^4:=by norm_num at Y ⊢;omega
  exact (projected G.grid.good G.grid.tint E V R D).screen
    (agree_digit (G.grid.down i).tint A)

end Torus.Pencil.Arbor.Depth.BranchRay.Fen
