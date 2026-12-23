import TorusFiveArborBranchRayFenFrameData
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
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ m₁ m₂ m₃:ℕ}


def PeakAt (f:ℕ→F) (A:F):Prop:=∃h:F,matrix f 2 h A=6

def DoubleAt (f:ℕ→F) (A:F):Prop:=∃h h':F,h≠h' ∧ matrix f 2 h A=6 ∧ matrix f 2 h' A=6

theorem Atlas.lower (G:Atlas z f A B C) (i l:F):
    12≤groupSize 3 3 (localf f i l) A:=by
  obtain ⟨_,Y⟩:=G.frame i l
  rw [matrix_sum,sumcol]
  apply twelve (Y.rows 0) (Y.rows 1) (Y.rows 2)
    (Y.side 1 2 0 (by decide) (by decide) (by decide))
    (Y.side 2 0 1 (by decide) (by decide) (by decide))
    (Y.side 0 1 2 (by decide) (by decide) (by decide))
  rw [←sumcol,←matrix_sum]
  rintro (V|V|V) <;>exact G.swap.fourteen i l V

theorem Atlas.many (G:Atlas z f A B C) (i l:F):36≤matrix (f ∘ put i) 4 l A:=by
  unfold matrix
  rw [((G.grid.down i).down l).full]
  have :=G.lower i l
  unfold localf at *
  norm_num;omega

theorem Atlas.hundred (G:Atlas z f A B C) (i:F):108≤matrix f 5 i A:=by
  unfold matrix
  rw [sizes,sum3]
  have :=G.many i 0;have :=G.many i 1;have :=G.many i 2
  unfold matrix at *
  omega

theorem Atlas.thirteen (G:Atlas z f A B C) (i l:F) (K:matrix (localf f i l) 2 h A=6):
    groupSize 3 3 (localf f i l) A≤13:=by
  have :=G.narrow i l G.hundred K
  omega

theorem Atlas.repeat (G:Atlas z f A B C) (i l:F) (K:PeakAt (localf f i l) A):
    PeakAt (localf f i l) B ∧ (DoubleAt (localf f i l) A ∨ DoubleAt (localf f i l) B):=by
  obtain ⟨_,Y⟩:=G.frame i l
  have R:=repeated (Y.rows 0) (Y.rows 1) (Y.rows 2)
    (Y.side 1 2 0 (by decide) (by decide) (by decide))
    (Y.side 2 0 1 (by decide) (by decide) (by decide))
    (Y.side 0 1 2 (by decide) (by decide) (by decide))
  obtain ⟨U,V⟩:=R (by rw [←sumcol,←matrix_sum];rintro (V|V|V) <;> exact G.thirteen i l V)
    (by rw [←sumcol,←matrix_sum];rintro (V|V|V) <;> exact G.swap.thirteen i l V)
    (by
      obtain ⟨h,Q⟩:=K
      rcases (show ∀h:F,h=0 ∨ h=1 ∨ h=2 by decide) h with rfl|rfl|rfl <;> tauto)
  constructor
  · rcases U with U|U|U <;>exact ⟨_,U⟩
  rcases V with ⟨X,Z⟩|⟨X,Z⟩|⟨X,Z⟩|⟨X,Z⟩|⟨X,Z⟩|⟨X,Z⟩
  · exact .inl ⟨0,1,by decide,X,Z⟩
  · exact .inl ⟨1,2,by decide,X,Z⟩
  · exact .inl ⟨2,0,by decide,X,Z⟩
  · exact .inr ⟨0,1,by decide,X,Z⟩
  · exact .inr ⟨1,2,by decide,X,Z⟩
  · exact .inr ⟨2,0,by decide,X,Z⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Fen
