import TorusFiveArborBranchRayGateConclusion
namespace Torus.Pencil.Arbor.Depth.BranchRay.Gulf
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
open Torus.Pencil.Arbor.Depth.BranchRay.Fen
open Torus.Pencil.Arbor.Depth.Shoal
open Torus.Pencil.Arbor.Depth.BranchRay.Ferry
open Torus.Pencil.Arbor.Depth.BranchRay.Forest
open Torus.Pencil.Arbor.Depth.BranchRay.Forge
open Torus.Pencil.Arbor.Depth.BranchRay.Foray
open Torus.Pencil.Arbor.Depth.BranchRay.Glen
open Torus.Pencil.Arbor.Depth.BranchRay.Moment
open Torus.Pencil.Arbor.Depth.BranchRay.Glass
open Torus.Pencil.Arbor.Depth.Confluence
open Torus.Pencil.Arbor.Depth.BranchRay.Gate

def width (M:F→F→ℕ) (i:F):ℕ:=M i 0+M i 1+M i 2

def across (M:F→F→ℕ) (i B r:F):ℕ:=M i B+Matrix.rays M i B r

structure Board (M:F→F→ℕ) (N:ℕ) (r:F):Prop where
  sign:r≠0
  many:69≤N
  full:width M 0+width M 1+width M 2=N
  bands:∀i:F,15≤width M i ∧ width M i≤27
  strong:∀i B:F,across M i B (-r)≤27
  weak:∀i B:F,0<M i B→Matrix.rays M i B r≤15
  both:∀i B:F,0<M i B→Matrix.rays M i B r+Matrix.rays M i B (-r)≤31

theorem three_cols (M:F→F→ℕ) (B:F) (R:r≠0):
    M B A+M B (A+r)+M B (A-r)=width M B:=by
  rcases Torus.Pencil.Trio.cases3 A with rfl|rfl|rfl <;>
    rcases (show ∀r:F,r≠0 → r=1 ∨ r=2 by decide) r R with rfl|rfl <;>
    simp only [width,zero_add,sub_self,show (0:F)-1=2 by decide,show (0:F)-2=1 by decide,
      show (1:F)+1=2 by decide,show (1:F)+2=0 by decide,
      show (2:F)+1=0 by decide,show (2:F)+2=1 by decide,
      show (2:F)-1=1 by decide,show (1:F)-2=2 by decide] <;>omega

theorem step_sum (g:F→ℕ) (i:F):g i+g (i+1)+g (i-1)=g 0+g 1+g 2:=by
  rcases Torus.Pencil.Trio.cases3 i with rfl|rfl|rfl <;>
    simp only [zero_add,sub_self,show (0:F)-1=2 by decide,
      show (1:F)+1=2 by decide,show (2:F)+1=0 by decide,show (2:F)-1=1 by decide] <;>omega

theorem Board.cross (G:Board M₁ N r) (i B:F):
    Matrix.rays M₁ i B r+Matrix.rays M₁ i B (-r)+width M₁ i+sumcol M₁ B=N+M₁ i B:=by
  have :=three_cols (A:=B) M₁ (i+1) G.sign
  have :=three_cols (A:=B) M₁ (i-1) G.sign
  have :=(step_sum (width M₁) i).trans G.full
  have :=step_sum (fun j=>M₁ j B) i
  simp only [Matrix.rays,sub_neg_eq_add,←sub_eq_add_neg,sumcol]
  omega

theorem Board.add (G:Board M₁ N r) (i s:F) (R:s≠0):
    across M₁ i 0 s+across M₁ i 1 s+across M₁ i 2 s=N:=by
  have U:=(step_sum (width M₁) i).trans G.full
  unfold width at U
  have :=rays_sum M₁ i R
  unfold across
  omega

theorem Board.lower (G:Board M₁ N r) (i B:F):15≤across M₁ i B (-r):=by
  have :=G.strong i 0
  have :=G.strong i 1
  have :=G.strong i 2
  have :=G.add i (-r) (neg_ne_zero.mpr G.sign)
  have :=G.many
  rcases Torus.Pencil.Trio.cases3 B with rfl|rfl|rfl <;>omega

end Torus.Pencil.Arbor.Depth.BranchRay.Gulf
