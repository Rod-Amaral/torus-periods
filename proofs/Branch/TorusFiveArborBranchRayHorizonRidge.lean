import TorusFiveArborBranchRayHorizonWarm
namespace Torus.Pencil.Arbor.Depth.BranchRay.Horizon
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

theorem ridge (H:Feasible 3 4 12 z) (P:Prefix 3 4 4 z)
    (Q:FlatView 3 4 4 q 2 z) (R:(q:F)≠0) (W:∀x<3^4,load 4 4 (q:F) z x<27)
    (S:∀i:F,∃v:ℕ,(v:F)≠0 ∧ FlatView 3 3 3 v 2 (child z i))
    (L:∀x<3^4,need 4 3 4 z x≤137):False:=by
  obtain ⟨g,T⟩:=P.tint
  have K (i:F):Basin (child z i) (g ∘ put i):=by
    refine ⟨H.restrict i,T.down H.lip i,fun x X=>?_⟩
    have :=Summit.price_full H.lip P X i 3
    have :=L _ (put_lt i X)
    norm_num only [Nat.reducePow,Nat.reduceAdd] at *
    omega
  have Z (i:F):twin (matrix (g ∘ put i) 2):=by
    obtain ⟨v,N,U⟩:=S i
    exact Horizon.shape (K i) U N
  have E (i u:F):0<matrix g 3 i u:=by
    obtain ⟨a,b,c,I,J,K₁,M⟩:=Z i
    change 0<groupSize 3 3 (g ∘ put i) u
    rw [matrix_sum,sumcol]
    rcases (show ∀a b c d:F,a≠b→a≠c→b≠c→d=a∨d=b∨d=c by decide)
      a b c u I J K₁ with rfl|rfl|rfl
    · simp [fun j=>(M j).1]
    · simp [fun j=>(M j).2.1]
    simp [fun j=>(M j).2.2]
  let i:F:=0
  have D (A:F) (Y:∀j:F,matrix (g ∘ put i) 2 j A=4):
      PartialPrefix 3 3 5 (child z i) (g ∘ put i) A:=by
    have M:matrix g 3 i A=12:=by
      change groupSize 3 3 (g ∘ put i) A=_
      rw [matrix_sum,sumcol,Y,Y,Y]
    apply Horizon.warm (K i) Y R
    · intro x X C
      have U:=W _ (put_lt i X)
      rw [load_step H.lip] at U
      have V:=cross_two T (i:=i) (A:=A) X C (q:F)
      change Matrix.rays (matrix g 3) i A (q:F)≤_ at V
      have D₁:=Harbor.row Q T rfl i A
      change matrix g 3 i A+Matrix.rays (matrix g 3) i A (q:F)=27 at D₁
      omega
    apply Gulf.proj H T (neg_ne_zero.mpr R)
    rw [Matrix.rays]
    exact Nat.add_pos_left (E _ _) _
  obtain ⟨A,B,C,I,J,K₁,M⟩:=Z i
  exact Prism.fail (A:=A) (B:=B) (C:=C) (g:=g ∘ put i) (z:=child z i)
    ⟨K i,I,J,K₁,D A (fun j=>(M j).1),D B (fun j=>(M j).2.1),M⟩
end Torus.Pencil.Arbor.Depth.BranchRay.Horizon
