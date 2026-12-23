import TorusFiveArborOrchardConclusion
namespace Torus.Pencil.Arbor.Depth.Jetty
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
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Groups
variable {I J L P R₀ S U₀ V W Y:ZMod 3}
open Torus.Chain.Canopy.Last
variable {u₀ v₀ c₀ t₀ b₀ p₀:ℤ}
variable {E₀:F→F}
variable {I₀ J₀ L₀:ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {v₁:ℕ→ℤ}
variable {α β κ ι:F}
open Torus.Pencil.Arbor.Depth.BranchRay.Apex
variable {M:F→F→ℕ} {a₁ a₂ b₁ b₂:F→F}
variable {ρ I₁ L₁ α₁:ZMod p} {φ:ℕ→ZMod p}
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
variable {r' h₀ h₁ h₂ k₀ k₁ k₂ g₀ g₁ g₂ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Tile
variable {L₁' T₁ T₂ T₃ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Mesh
open Torus.Pencil.Arbor.Depth.BranchRay.Rim
open Torus.Pencil.Arbor.Depth.BranchRay.Peak
open Torus.Pencil.Arbor.Depth.BranchRay.Summit
open Torus.Pencil.Arbor.Depth.BranchRay
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
open Torus.Pencil.Arbor.Depth.Sheaf
open Torus.Pencil.Arbor.Depth.Reciprocal
open Torus.Pencil.Arbor.Depth.Survey
open Torus.Pencil.Arbor.Depth.Screen
open Torus.Pencil.Arbor.Depth.BranchRay.Vale
open Torus.Pencil.Arbor.Depth.BranchRay.Prism
open Zebra (pocket pocket_info pocket_size track)
variable {C₀: F} {j₀ D₀ : ℕ}
open Torus.Pencil.Arbor.Depth.Confluence
variable {C₁:F} {k₁ k₂:ℕ}

variable {E:F→ℕ}
open Torus.Pencil.Arbor.Depth.Orchard

abbrev frame (d:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A:F):F→F→ℕ:=bins 1 f (tint 3 d z) A

theorem frame_sum (d:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A i:F):
    total (frame d z f A i)=groupSize 3 1 (f ∘ put i) A:=
  (total_sum _).trans (bin_total _ _ _ _ _)

theorem frame_bound (d:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A i:F):
    total (frame d z f A i)≤3:=by
  rw [frame_sum]
  have :=away_sum 3 1 (f ∘ put i) A
  omega

theorem peak_bound (H:Lip 3 z) (P:PartialPrefix 3 2 d z f A)
    (X:x<3^2) (C:f x=A) (r:F):
    Confluence.peak (frame d z f A) r≤Flow.toll 3 2 z x d r:=by
  have K (i u:F):Zebra.hit (frame d z f A) i u r≤Flow.toll 3 2 z x d r:=by
    unfold Zebra.hit
    split
    · omega
    next Q=>
      obtain ⟨y,Y⟩:=card_pos.mp (Nat.pos_of_ne_zero Q)
      obtain ⟨Y,U,V⟩:=mem_filter.mp Y
      have W:=mem_range.mp Y
      have L:=put_lt i W
      have T:=toll_ge L (P x X C _ L U) r
      rw [load_step H] at T
      exact (cross_bins P W U V r).trans ((Nat.le_add_right _ _).trans T)
  have E (i:F):Zebra.peak (frame d z f A) i r≤Flow.toll 3 2 z x d r:=
    max_le (K _ 0) (max_le (K _ 1) (K _ 2))
  exact max_le (E 0) (max_le (E 1) (E 2))

theorem ceiling (X:x<3^2) (U:∀y<3^2,load 2 d r z y≤3):Flow.toll 3 2 z x d r≤3:=by
  have B:gap 2 d r z x≤3-load 2 d r z x:=gap_le (fun y Y _=>by have:=U y Y;omega)
  unfold Flow.toll
  have :=U x X
  omega

theorem zero_price (m d x:ℕ) (z:ℕ→ℤ):need m 0 d z x=total (Flow.toll 3 m z x d):=by
  rw [←Flow.need_three,Flow.need,total_sum]
  let g:F→ℕ×F:=fun r=>(0,r)
  have K:Tree.Allowed 3 (0+1)=univ.image g:=by
    ext ⟨k,r⟩
    simp [g,allowed_iff]
    omega
  rw [K,sum_image]
  · simp [g]
  exact fun _ _ _ _ Q=>(Prod.mk.inj Q).2

end Torus.Pencil.Arbor.Depth.Jetty
