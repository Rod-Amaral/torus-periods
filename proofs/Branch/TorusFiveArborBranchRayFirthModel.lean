import TorusFiveArborBranchRayFirthReach
namespace Torus.Pencil.Arbor.Depth.BranchRay.Firth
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


theorem Plane.island (M:Plane k 3 n z f):∃D:Quorum.Poll,Ledger 3 z f D:=by
  have K:=M.good.high_odd (by decide)
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  choose L E using fun i:F=>(M.down i).board
  have G:Rows 2 z f L:=E
  have H:=M.beam (d:=3) (by decide)
  have T:=M.low
  have Q:=M.tips
  refine ⟨_,Firth.up G H T ?_⟩
  intro i A B O J W
  by_cases U:Binary 3 (f ∘ put i) A B
  · exact (M.down i).binary U O
  have P:=apart_case G H T O J W U
  have E:PartialPrefix 3 3 4 (child z i) (f ∘ put i) A:=by
    apply (M.down i).eighteen P.full
    intro r R x X C
    have :=exposure G H T O J W U R X C
    norm_num at this ⊢
    omega
  have V (l:F) (I:i≠l):PartialPrefix 3 3 4 (child z l) (f ∘ put l) B:=by
    apply (M.down l).across (P.off _ I) O (P.broad _ I)
    exact fun _ R _ X C=>thin P H T I R X C
  have h₁:Lip 3 (child z i):=(M.down i).good.lip
  apply Fit.join h₁
  intro h
  have D:=Fern.descend h₁ E h
  have M₁:=((Q.down i).down h).span ((Q.down i).level P.full h)
  have S:Reciprocal.Block 3 1 2 (put h) (child z i) (child (child z i) h):=
    (Reciprocal.Block.same 3 2 (child (child z i) h)).prepend h₁
  have F₁:=Fern.cascade M₁ D (fun _ R _ X C=>relay_apart P H T Q V S R X C)
  exact fun _ X C _ Y P _=>F₁ _ X C _ Y P

theorem Plane.rows (M:Plane k 4 n z f):∃L:F→Quorum.Poll,Rows 3 z f L∧Fern.Limits (3^3) L:=by
  have K:=M.good.high_odd (by decide)
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  choose L E using fun i:F=>(M.down i).island
  exact ⟨L,E,limits E (M.beam (by decide)) M.low⟩

theorem Plane.model (M:Plane k 4 n z f):
    ∃D:Quorum.Poll,Quorum.Model 4 f D ∧ Above 81 D:=by
  obtain ⟨L,G,K⟩:=M.rows
  exact ⟨_,Quorum.Model.join (fun i=>(G i).model) K.rules,K.dense⟩

theorem Plane.large (M:Plane k 4 n z f):
    ∃A:F,108*3^k≤groupSize 3 (k+4+1) f A:=by
  obtain ⟨_,G,_⟩:=M.model
  obtain ⟨A,W⟩:=G.scale.large
  refine ⟨A,?_⟩
  rw [M.full,G.count,mul_comm]
  apply Nat.mul_le_mul_left
  norm_num at W
  omega

theorem large729 (H:Feasible 3 6 n z) (T:Tint 3 6 4 z f) (Q:¬ConstantClass 6 4 f):
    ∃A:F,324≤groupSize 3 6 f A:=
  (show Plane 1 4 n z f from ⟨H,T,Q⟩).large

end Torus.Pencil.Arbor.Depth.BranchRay.Firth
