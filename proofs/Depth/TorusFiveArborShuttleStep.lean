import TorusFiveArborShuttleCycle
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

def separate (k d:ℕ) (r:F) (z:ℕ→ℤ) (x:ℕ) (U:Finset ℕ) (l h:F):Prop:=
  ∀q:ℕ,(q:F)=r → ∀y∈U,(y:F)=l → Chord.Near k d q z x y →
    ∀w∈U,(w:F)=h → Chord.Near k d q z x w → False

theorem lower_sep (P:Spray m d r z x U) (Q:Spray m d r z u U) (H:Feasible 3 (m+1) n z)
    (R:r≠0) (M:(x:F)=i) (I:i≠l) (J:i≠h) (V:l≠h)
    (L:∀y∈U,(y:F)=l ∨ (y:F)=h) (K:0<k) (Z:k≤m)
    (E:Exact 3 k ((u:ℤ)-x)) (A₁:(3:ℤ)^(k+1+d)∣z u-z x)
    (W:separate (k+1) d r z x U l h):separate k d r z x U l h:=by
  intro q D y Y C B w F₁ C' B'
  obtain ⟨t,T⟩:=extend_bump P Y B
  obtain ⟨t',T'⟩:=extend_bump P F₁ B'
  obtain ⟨a,E₁⟩:=E.1
  apply cycle (beam k d q z x U l) (beam k d q z x U h)
    (apart (D.trans_ne R) E₁ E.2 I J V) _ _ ⟨t,y,Y,C,T⟩ ⟨t',w,F₁,C',T'⟩
  · intro j
    obtain ⟨v,Y₁,G⟩:=Q.all_cast H R ((bump_cast K q j).trans D) (by omega:k+1≤m+1)
    rcases L _ Y₁ with K₁|K₁
    · exact .inl (moving_beam K E₁ A₁ I M Y₁ K₁ G)
    exact .inr (moving_beam K E₁ A₁ J M Y₁ K₁ G)
  intro j U₁ U₂
  obtain ⟨a,K₁,L₁,X₁⟩:=U₁
  obtain ⟨b,K₂,L₂,X₂⟩:=U₂
  exact W _ ((bump_cast K q j).trans D) _ K₁ L₁ X₁ _ K₂ L₂ X₂

end Torus.Pencil.Arbor.Depth.Shuttle
