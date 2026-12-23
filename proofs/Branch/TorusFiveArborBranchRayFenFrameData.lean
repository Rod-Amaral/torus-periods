import TorusFiveArborBranchRayFenFrame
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


structure Frame (f:ℕ→F) (A B C:F) (u:F→ℕ):Prop where
  rows:∀i:F,Row (matrix f 2 i A) (matrix f 2 i B) (matrix f 2 i C) (u i)
  side:∀i l h:F,i≠l→i≠h→l≠h→Sideline (matrix f 2 h C) (u i) (u l)

theorem Atlas.frame (G:Atlas z f A B C) (i l:F):
    ∃u:F→ℕ,Frame (localf f i l) A B C u:=by
  have P:=((G.grid.down i).down l)
  choose L E using fun j:F=>(P.down j).pairs
  have R:Fern.Rows 1 (localz z i l) (localf f i l) L:=E
  have K:=Firth.limits R (P.beam (by decide)) P.low
  have Y:=G.off i l (Quorum.Model.join (fun j=>(R j).model) K.rules)
  refine ⟨fun i=>(L i).win A,?_,?_⟩
  · intro j
    have X:=sum3labels (localf f i l ∘ put j) 2 G.ne G.left G.right
    have U:=(K.parts G.ne G.left G.right Y j).1
    have :=(K.scale j).small A
    have :=(K.scale j).small B
    have :=(K.scale j).room A
    have :=(K.scale j).room B
    have :=K.above j A
    have :=K.above j B
    unfold Row matrix
    rw [(R j).model.count A,(R j).model.count B,(R j).model.count C] at X ⊢
    norm_num only [Nat.reducePow,Nat.reduceAdd] at *
    omega
  intro j u v I J P
  unfold Sideline matrix
  rw [(R v).model.count C,absent_row Y v]
  have X₁:=(K.parts G.ne G.left G.right Y j).1
  have X₂:=(K.parts G.ne G.left G.right Y u).1
  have X₃:=K.rules.equal I J P G.ne G.left G.right Y
  have X₄:=K.rules.first j u v A B C I J P G.ne G.left G.right
  have X₅:=K.rules.first j u v B A C I J P G.ne.symm G.right G.left
  norm_num only [Nat.reducePow,Nat.reduceAdd] at *
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Fen
