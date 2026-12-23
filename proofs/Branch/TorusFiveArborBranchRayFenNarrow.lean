import TorusFiveArborBranchRayFenCharge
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


theorem Atlas.ceiling (G:Atlas z f A B C) (i:F) (N:∀j:F,M≤matrix f 5 j A)
    (X:x<3^5) (C₀:f (put i x)=A):2*M+3*need 5 2 5 (child z i) x≤1701:=by
  have K:=Groups.price_step G.grid.good.lip (agree_digit G.grid.tint A) (i:=i) X C₀ 2
  rw [row_sum (i:=i) 5 f A zero_ne_one] at K
  have L:=Reserve.upper G.grid.good (b:=2) (D:=5) rfl (put_lt i X)
  have :=N (i+1);have :=N (i-1)
  unfold matrix at *
  norm_num only [Nat.reducePow,Nat.reduceAdd,Nat.reduceMul] at K L
  omega

theorem Atlas.narrow (G:Atlas z f A B C) (i l:F) (N:∀j:F,M≤matrix f 5 j A)
    (K:matrix (localf f i l) 2 h A=6):2*M+27*groupSize 3 3 (localf f i l) A≤567:=by
  obtain ⟨_,x,X,D,U⟩:=G.cluster i l K
  have R:=Rime.ray_tail (G.grid.down i).good.lip (agree_digit (G.grid.down i).tint A)
    (i:=l) X D rfl 2
  have V:=G.ceiling i N (put_lt l X) D
  have L:=((G.grid.down i).down l).full A
  unfold localz localf at *
  rw [L] at U
  norm_num only [Nat.reduceAdd,Nat.reducePow] at U V R
  omega

theorem Atlas.fourteen (G:Atlas z f A B C) (i l:F) (K:matrix (localf f i l) 2 h A=6):
    groupSize 3 3 (localf f i l) A≤14:=by
  have :=G.narrow i l G.ninety K
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Fen
