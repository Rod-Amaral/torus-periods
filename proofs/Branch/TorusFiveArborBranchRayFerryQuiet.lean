import TorusFiveArborBranchRayFerryLimit
namespace Torus.Pencil.Arbor.Depth.BranchRay.Ferry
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

theorem quiet (H:Feasible 3 3 (n+1) z) (T:Tint 3 3 1 z f)
    (S:Solid 3 2 (f ∘ put i) A) (L:groupSize 3 3 f A≤18):
    Quiet 3 2 (child z i):=by
  by_contra Q
  have P:Prefix 3 2 1 (child z i):=fun _ X _ Y=>
    ((T.down H.lip i).diff X Y).mp ((S _ X).trans (S _ Y).symm)
  have V (r:F) (R:r≠0):Matrix.rays (matrix f 2) i A r≤3:=by
    obtain ⟨x,X,M⟩:=Stream.floor (H.restrict i) P.flat Q R
    have :=Peak.limit H T R (i:=i) X (S _ X)
    norm_num only [Nat.reducePow,Nat.reduceAdd] at *
    omega
  have X:=V 1 one_ne_zero
  have Y:=V (-1) (by decide)
  rw [Matrix.rays,←sub_eq_add_neg,sub_neg_eq_add] at Y
  rw [Matrix.rays] at X
  have E₁:=Peak.three_labels (f ∘ put (i+1)) 2 A one_ne_zero
  have E₂:=Peak.three_labels (f ∘ put (i-1)) 2 A one_ne_zero
  rw [row_sum (i:=i) 2 f A zero_ne_one,full_size S] at L
  unfold matrix at *
  norm_num only [Nat.reducePow,Nat.reduceAdd] at *
  omega

theorem Stage.nine (G:Stage z f) (W:Orchard.Mixed 3 f)
    (S:Solid 3 2 ((f ∘ put i) ∘ put l) A):
    Quiet 3 2 (localz z i l):=
  quiet (G.good.restrict i) (G.tint.down G.good.lip i) S (G.all18 W i A)

theorem Stage.deep (G:Stage z f) (W:Orchard.Mixed 3 f)
    (S:Solid 3 2 ((f ∘ put i) ∘ put l) A):
    Silent 3 1 3 (localz z i l):=by
  have H:=G.good.restrict i
  have Y:Beyond 3 2 (f ∘ put i) l A:=by
    have V:=W i A
    unfold Solid at V
    push Not at V
    obtain ⟨x,X,E⟩:=V
    obtain ⟨o,w,Z,rfl⟩:=breakdown X
    exact ⟨o,fun M=>by subst o;exact E (S _ Z),w,Z,E⟩
  have O:OpenLevels 3 3 2 3 z f A:=fun _ U V=>by omega
  have L:=(O.step G.good G.tint (W.away i A)).step H (G.tint.down G.good.lip i) Y
  apply spareChain (H.restrict l)
  intro d K
  by_cases J:d=0
  · subst d
    refine ⟨1,one_ne_zero,fun x X=>?_⟩
    rw [G.nine W S _ X 1 (mem_units.mpr one_ne_zero)]
    decide
  exact (L _ (by omega) K).fill S

end Torus.Pencil.Arbor.Depth.BranchRay.Ferry
