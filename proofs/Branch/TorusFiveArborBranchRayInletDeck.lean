import TorusFiveArborBranchRayInletLock
namespace Torus.Pencil.Arbor.Depth.BranchRay.Inlet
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
open Torus.Pencil.Arbor.Depth.BranchRay.Gulf
open Torus.Pencil.Arbor.Depth.BranchRay.Glade
open Torus.Pencil.Arbor.Depth.BranchRay.Grotto
variable {δ:ℕ}
open Torus.Pencil.Arbor.Depth.BranchRay.Gale
open Torus.Pencil.Arbor.Depth.BranchRay.Guyot
open Torus.Pencil.Arbor.Depth.Reciprocal
open Torus.Pencil.Arbor.Depth.BranchRay.Harbor
open Torus.Pencil.Arbor.Depth.BranchRay.Haven
open Torus.Pencil.Arbor.Depth.BranchRay.Peak
open Torus.Pencil.Arbor.Depth.BranchRay.Horizon

def deck:List ℕ:=[9,36,63,90,306,360,603,630,900]

theorem Packed.row (V:Packed f A) (i:F):
    matrix f 2 i A=0 ∨ matrix f 2 i A=3 ∨ matrix f 2 i A=6 ∨ matrix f 2 i A=9:=by
  have K:matrix f 2 i A=sumcol (matrix (f ∘ put i) 1) A:=matrix_sum _ _ _
  rw [K,sumcol]
  have :=V i 0
  have :=V i 1
  have :=V i 2
  omega

theorem Packed.live (V:Packed f A) (D:0<matrix f 2 i A):
    ∃o:F,3≤matrix (f ∘ put i) 1 o A:=by
  by_contra! L
  have K:matrix f 2 i A=sumcol (matrix (f ∘ put i) 1) A:=matrix_sum _ _ _
  rw [K,sumcol] at D
  have :=V i 0;have :=L 0
  have :=V i 1;have :=L 1
  have :=V i 2;have :=L 2
  omega

theorem deck_many (H:Feasible 3 3 11 z) (T:Tint 3 3 2 z f)
    (V:∀u:F,Packed f u) (i:F):∃u:F,6≤matrix f 2 i u:=by
  by_contra! W
  have P (u:F):matrix f 2 i u≤3:=by have :=(V u).row i;have:=W u;omega
  have F₁:matrix f 2 i 0+matrix f 2 i 1+matrix f 2 i 2=9:=col_sum _ 2
  obtain ⟨o,Y⟩:=(V 0).live (i:=i) (by have:=P 1;have:=P 2;omega)
  have D:=(Peak.table (H.restrict i) (T.down H.lip i) (fun _ u _=>P u)).2.1 o 0
  omega

theorem deck_row (H:Feasible 3 3 11 z) (T:Tint 3 3 2 z f)
    (V:∀u:F,Packed f u) (i:F):Matrix.label (matrix f 2 i)∈deck:=by
  have D:matrix f 2 i 0+matrix f 2 i 1+matrix f 2 i 2=9:=col_sum _ 2
  have :=(V 0).row i
  have :=(V 1).row i
  have :=(V 2).row i
  obtain ⟨u,Y⟩:=deck_many H T V i
  simp only [Matrix.label,deck,List.mem_cons,List.not_mem_nil,or_false]
  rcases Torus.Pencil.Trio.cases3 u with rfl|rfl|rfl <;>omega

set_option synthInstance.maxSize 12000
set_option maxHeartbeats 13000000
set_option maxRecDepth 8192

theorem deck_table:∀a∈deck,∀b∈deck,∀c∈deck,
    let M:=Peak.field3 a b c
    tiny M → 10≤High M:=by decide +kernel

theorem deck_high (H:Feasible 3 3 11 z) (T:Tint 3 3 2 z f)
    (V:∀u:F,Packed f u):∃u:F,10≤groupSize 3 3 f u:=by
  have K:=deck_row H T V
  have D:=deck_table _ (K 0) _ (K 1) _ (K 2)
  rw [Peak.decode] at D
  obtain ⟨u,L⟩:=Peak.getHigh (matrix f 2)
  refine ⟨u,?_⟩
  rw [matrix_sum,←L]
  exact D fun _ _ I=>⟨Matrix.rays_bound H T I one_ne_zero,
    Matrix.rays_bound H T I (by decide:(2:F)≠0)⟩
end Torus.Pencil.Arbor.Depth.BranchRay.Inlet
