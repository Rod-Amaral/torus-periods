import TorusFiveArborShuttleQuiet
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

def pairRows (m:ℕ) (f:ℕ→F) (i A r:F):Finset ℕ:=
  pocket m f (A+r) (i+1) ∪ pocket m f (A-r) (i-1)

theorem split_rows (Y:y∈pairRows m f i A r): (y:F)=i+1 ∨ (y:F)=i-1:=
  (mem_union.mp Y).imp (fun K=>(pocket_info K).2.2) (fun K=>(pocket_info K).2.2)

theorem pair_size (f:ℕ→F) (m:ℕ) (i A r:F):
    (pairRows m f i A r).card=Matrix.rays (matrix f m) i A r:=by
  have I:i+1≠i-1:=(show ∀i:F,i+1≠i-1 by decide) i
  have U:Disjoint (pocket m f (A+r) (i+1)) (pocket m f (A-r) (i-1)):=by
    exact disjoint_left.mpr fun _ X Y=>I ((pocket_info X).2.2.symm.trans (pocket_info Y).2.2)
  rw [pairRows,card_union_of_disjoint U,pocket_size,pocket_size,Matrix.rays]

theorem aim_at (T:Tint 3 (m+1) d z f) (X:x∈pocket m f A i) (Y:y∈pocket m f B l)
    (I:i≠l) (P:B-A=r*(l-i)):
    y<3^(m+1) ∧ Exact 3 0 ((y:ℤ)-x) ∧ matchAt 3 d 0 r ((y:ℤ)-x) (z y-z x):=by
  obtain ⟨x,X₁,rfl⟩:=mem_image.mp X
  obtain ⟨X,C⟩:=mem_filter.mp X₁
  obtain ⟨y,Y₁,rfl⟩:=mem_image.mp Y
  obtain ⟨Y,E⟩:=mem_filter.mp Y₁
  exact ⟨put_lt l (mem_range.mp Y),Sector.aim T (mem_range.mp Y) (mem_range.mp X) E C P I⟩

theorem work (T:Tint 3 (m+1) d z f) (G:Matrix.rays (matrix f m) i A r=3^m)
    (X:x∈pocket m f A i):
    Spray m d r z x (pairRows m f i A r):=by
  refine ⟨(pocket_info X).1,(pair_size _ _ _ _ _).trans G,?_⟩
  intro y Y
  rcases mem_union.mp Y with Q|Q
  · exact aim_at T X Q (by simp) (by ring)
  exact aim_at T X Q ((show ∀i:F,i≠i-1 by decide) i) (by ring)

theorem cleared (H:Feasible 3 (m+1) n z) (T:Tint 3 (m+1) d z f)
    (G:∀r:F,r≠0 → Matrix.rays (matrix f m) i A r=3^m):
    Clean m d z (pocket m f A i):=by
  intro v V w W r R
  let L:=pairRows m f i A r
  have K:Reciprocal.Facing 3 (m+1) d r z L (pocket m f A i):=by
    refine ⟨fun y Y=>((work T (G r R) V).point _ Y).1,fun _ X=>(pocket_info X).1,?_,?_⟩
    · rw [Nat.add_sub_cancel]
      exact (pair_size _ _ _ _ _).trans (G r R)
    intro y Y x X
    obtain ⟨_,E,Q⟩:=(work T (G r R) X).point _ Y
    constructor
    · unfold Exact at E ⊢
      rw [←neg_sub (y:ℤ),dvd_neg,dvd_neg]
      exact E
    unfold matchAt at Q ⊢
    simpa only [neg_sub,←mul_neg] using Int.ModEq.neg Q
  exact K.closed H.free R V W

end Torus.Pencil.Arbor.Depth.Shuttle
