import TorusFiveArborShoalSelect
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

structure Spray (m d:ℕ) (r:F) (z:ℕ→ℤ) (x:ℕ) (U:Finset ℕ):Prop where
  start:x<3^(m+1)
  size:U.card=3^m
  point:∀y∈U,y<3^(m+1) ∧ Exact 3 0 ((y:ℤ)-x) ∧ matchAt 3 d 0 r ((y:ℤ)-x) (z y-z x)

theorem sep (H:Feasible 3 (m+1) n z) (X:x<3^(m+1)) (R:(q:F)≠0)
    (Y:y<3^(m+1)) (E:Exact 3 0 ((y:ℤ)-x)) (P:Chord.Near (m+1) d q z x y)
    (W:w<3^(m+1)) (K:Exact 3 0 ((w:ℤ)-x)) (Q:Chord.Near (m+1) d q z x w):y=w:=by
  have J:=Torus.Pencil.unique (d:=d) (t:=q) H.free X R
  rw [←card_filter] at J
  exact card_le_one.mp J y
    (mem_filter.mpr ⟨mem_range.mpr Y,⟨by rintro rfl;exact E.2 (by simp),P⟩⟩) w
    (mem_filter.mpr ⟨mem_range.mpr W,⟨by rintro rfl;exact K.2 (by simp),Q⟩⟩)

theorem Spray.all (P:Spray m d r z x U) (H:Feasible 3 (m+1) n z) (R:r≠0):
    ∀q∈Chord.rays m r,∃y∈U,Chord.Near (m+1) d q z x y:=by
  have L (y:ℕ) (Y:y∈U):∃q∈Chord.rays m r,Chord.Near (m+1) d q z x y:=by
    obtain ⟨_,E,T⟩:=P.point y Y
    obtain ⟨q,K,J,W⟩:=Sector.extend E T (by omega:0<m+1)
    exact ⟨q,mem_filter.mpr ⟨mem_range.mpr K,J⟩,W⟩
  choose! g V using L
  have S:U.image g⊆Chord.rays m r:=by
    intro w W
    obtain ⟨y,Y,rfl⟩:=mem_image.mp W
    exact (V y Y).1
  have I:Set.InjOn g U:=by
    intro y Y w W E
    have Q:=(V w W).2
    rw [←E] at Q
    exact sep H P.start ((mem_filter.mp (V y Y).1).2.trans_ne R)
      (P.point y Y).1 (P.point y Y).2.1 (V y Y).2 (P.point w W).1 (P.point w W).2.1 Q
  have B:U.image g=Chord.rays m r:=eq_of_subset_of_card_le S
    (by rw [card_image_iff.mpr I,P.size,Chord.rays_card])
  intro q Q
  rw [←B] at Q
  obtain ⟨y,Y,rfl⟩:=mem_image.mp Q
  exact ⟨y,Y,(V y Y).2⟩

end Torus.Pencil.Arbor.Depth.Shuttle
