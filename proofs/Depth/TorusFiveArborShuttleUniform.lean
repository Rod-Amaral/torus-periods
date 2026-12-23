import TorusFiveArborShuttleStep
namespace Torus.Pencil.Arbor.Depth.Shuttle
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
open Torus.Pencil.Arbor.Depth.Jetty
variable {N₀ T₀ K₀ B₀:ℕ}
open Torus.Pencil.Arbor.Depth.Spire
open Torus.Pencil.Arbor.Depth.Chord
variable {U₁ U₂ U₃ : Finset ℕ} {a₀ b₀ p₀:F}
set_option synthInstance.maxSize 20000
set_option maxHeartbeats 32000000
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Pillar
open Torus.Pencil.Arbor.Depth.Shoal
variable {b₁' b₂' t₁ t₂: F} {u₄:ℤ}

def variedAt (m:ℕ) (U:Finset ℕ) (x:ℕ):Prop:=
  ∀k:ℕ,0<k → k≤m → ∃u∈U,Exact 3 k ((u:ℤ)-x)

theorem one_row (H:Feasible 3 (m+1) n z) (R:r≠0)
    (T:∀w∈U₁,Spray m d r z w U) (X:x∈U₁) (M:(x:F)=i)
    (I:i≠l) (J:i≠h) (V:l≠h) (L:∀y∈U,(y:F)=l ∨ (y:F)=h)
    (P:∀k:ℕ,0<k → k≤m → ∀u∈U₁,Exact 3 k ((u:ℤ)-x) → (3:ℤ)^(k+1+d)∣z u-z x)
    (Z:variedAt m U₁ x)
    (Y:y∈U) (F₁:(y:F)=l) (W:w∈U) (F₂:(w:F)=h):False:=by
  have B:=T x X
  have D:∀a k:ℕ,0<k → a+k=m+1 → separate k d r z x U l h:=by
    intro a
    induction a with
    | zero=>
      intro k K A
      rw [show k=m+1 by omega]
      intro q Q y Y E U₁ w W F₃ U₂
      obtain ⟨Y₁,Y₂,_⟩:=B.point _ Y
      obtain ⟨W₁,W₂,_⟩:=B.point _ W
      have :=sep H B.start (Q.trans_ne R) Y₁ Y₂ U₁ W₁ W₂ U₂
      exact V (E.symm.trans (by rw [this,F₃]))
    | succ a ih=>
      intro k K A
      obtain ⟨u,N,E⟩:=Z k K (by omega)
      exact lower_sep B (T u N) H R M I J V L K (by omega) E
        (P k K (by omega) _ N E) (ih _ (by omega) (by omega))
  have A (v:ℕ) (U₁:v∈U):Chord.Near 1 d r.val z x v:=by
    have :=(B.point _ U₁).2.2
    simpa [Chord.Near,Tree.fits,matchAt] using this
  exact D m 1 (by decide) rfl r.val (ZMod.natCast_zmod_val r) _ Y F₁ (A y Y) _ W F₂ (A w W)

end Torus.Pencil.Arbor.Depth.Shuttle
