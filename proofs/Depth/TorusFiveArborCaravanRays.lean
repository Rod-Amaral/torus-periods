import TorusFiveArborSpireHeight
namespace Torus.Pencil.Arbor.Depth.Caravan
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

abbrev box (f:ℕ→F) (A i:F):Finset ℕ:=pocket 2 f A i

noncomputable def arc (z:ℕ→ℤ) (x q:ℕ) (U:Finset ℕ):Finset ℕ:=U.filter (Chord.Near 2 2 q z x)

noncomputable def shadows (z:ℕ→ℤ) (x:ℕ) (r:F) (U:Finset ℕ):Finset ℕ:=
  (Chord.rays 1 r).filter fun q=>(arc z x q U).Nonempty

theorem enter (X:x<3^2) (C:f (put i x)=A):put i x∈box f A i:=
  mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_range.mpr X,C⟩,rfl⟩

theorem leave (U:x∈box f A i):∃y<3^2,f (put i y)=A ∧ x=put i y:=by
  obtain ⟨y,Y,rfl⟩:=mem_image.mp U
  exact ⟨y,mem_range.mp (mem_filter.mp Y).1,(mem_filter.mp Y).2,rfl⟩

theorem different (X:x∈box f A i) (Y:y∈box f B l) (I:i≠l):
    Exact 3 0 ((y:ℤ)-x):=by
  obtain ⟨x,_,_,rfl⟩:=leave X
  obtain ⟨y,_,_,rfl⟩:=leave Y
  exact exact_edge I.symm _ _

theorem spread (T:Tint 3 3 2 z f) (X:x∈box f A i) (Y:y∈box f B l)
    (I:i≠l) (D:B-A=r*(l-i)):
    ∃q∈Chord.rays 1 r,Chord.Near 2 2 q z x y:=by
  obtain ⟨x,X₁,C,rfl⟩:=leave X
  obtain ⟨y,Y₁,V,rfl⟩:=leave Y
  obtain ⟨U,W⟩:=Sector.aim T Y₁ X₁ V C D I
  obtain ⟨q,Q,E,P⟩:=Sector.extend U W (by decide:0<2)
  exact ⟨q,mem_filter.mpr ⟨mem_range.mpr Q,E⟩,P⟩

theorem visible (T:Tint 3 3 2 z f) (X:x∈box f A i) (I:i≠l) (D:B-A=r*(l-i)):
    matrix f 2 l B≤∑q∈shadows z x r (box f B l), (arc z x q (box f B l)).card:=by
  rw [←pocket_size f B l]
  refine le_trans (card_le_card ?_) (card_biUnion_le)
  intro y Y
  obtain ⟨q,Q,W⟩:=spread T X Y I D
  have P:y∈arc z x q (box f B l):=mem_filter.mpr ⟨Y,W⟩
  exact mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨Q,⟨y,P⟩⟩,P⟩

theorem piece (H:Feasible 3 3 n z) (X:x∈box f A i) (I:i≠l)
    (U:U₁⊆box f B l) (R:(q:F)≠0)
    (V:∀y∈U₁,Chord.Near 2 2 q z x y):U₁.card≤3:=by
  apply Chord.slots H (pocket_info X).1 R (a:=1) (d:=2)
  exact fun y Y=>⟨(pocket_info (U Y)).1,different X (U Y) I,V _ Y⟩

end Torus.Pencil.Arbor.Depth.Caravan
