import TorusFiveArborShoalLocal
namespace Torus.Pencil.Arbor.Depth.Shoal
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

theorem no_solid (G:Layer 3 3 6 z f) (W:Orchard.Mixed 3 f)
    (M:∀l:F,Orchard.Mixed 2 (f ∘ put l)) (V:Binary 4 f A B) (N:A≠B)
    (l i o C:F) (S:Solid 3 1 (((f ∘ put l) ∘ put i) ∘ put o) C):False:=by
  have K:=(get_nine (G.down W l) (M l) i).2.2.2 ⟨C,o,(full_size S).ge⟩
  obtain ⟨u,h,R,P⟩:=K
  rw [sum_nine] at P
  have T:Solid 3 1 (((f ∘ put l) ∘ put i) ∘ put h) u:=enough R
  have Q:5≤matrix (f ∘ put l) 2 i u:=by rcases P with ⟨D,_⟩|⟨D,_⟩ <;>omega
  have Y:0<3^1:=by decide
  rcases V _ (put_lt l (put_lt i (put_lt h Y))) with L|L
  · have Z:u=A:=(T _ Y).symm.trans L
    subst u
    exact no_large G W M V N Q T
  have Z:u=B:=(T _ Y).symm.trans L
  subst u
  exact no_large G W M V.swap N.symm Q T

theorem all_mixed (G:Layer 3 3 6 z f) (W:Orchard.Mixed 3 f)
    (V:Node 3 z f A B) (U:Node 3 z f B A):¬ConstantClass 4 3 f:=by
  intro K
  obtain ⟨l,K⟩:=slice_down K
  obtain ⟨i,K⟩:=slice_down K
  obtain ⟨o,x,_,K⟩:=slice_down K
  exact no_solid G W (rows9 V U W) V.binary V.ne l i o _ (fun y Y=>K y Y (by simp))

end Torus.Pencil.Arbor.Depth.Shoal
