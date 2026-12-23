import TorusFiveArborBranchRayFerryBoundary
namespace Torus.Pencil.Arbor.Depth.BranchRay.Forest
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

def Roomy (m d q:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A:F):Prop:=
  ∀r:F,r≠0→∀x<3^m,f x=A→load m d r z x≤q

theorem Roomy.down (P:Roomy (m+1) d q z f A) (H:Lip 3 z) (R:q<3*(v+1)) (i:F):
    Roomy m d v (child z i) (f ∘ put i) A:=by
  intro r N x X C
  have E:=P r N _ (put_lt i X) C
  rw [load_step H] at E
  omega

theorem total4 (P:Pattern f i A B C):
    groupSize 3 4 f A=33 ∧ groupSize 3 4 f B=48 ∧ groupSize 3 4 f C=0:=by
  obtain ⟨l,h,I,J,K⟩:∃l h:F,i≠l ∧ i≠h ∧ l≠h:=
    ⟨i+1,i-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) i⟩
  rw [sum_total f 3 A I J K,sum_total f 3 B I J K,sum_total f 3 C I J K]
  obtain ⟨D,E,Z⟩:=P.off _ I
  obtain ⟨U,V,Y⟩:=P.off _ J
  rw [P.a,P.b,P.c,D,E,Z,U,V,Y]
  decide

theorem first_bound (P:Pattern f i A B C) (l:F):9≤matrix f 3 l A:=by
  by_cases I:i=l
  · subst l;rw [P.a];decide
  exact le_of_eq (P.off _ I).1.symm

theorem first_busy (P:Pattern f i A B C):busy (matrix f 3) i A:=by
  obtain ⟨l,h,I,J,K⟩:∃l h:F,i≠l ∧ i≠h ∧ l≠h:=
    ⟨i+1,i-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) i⟩
  have :=P.off _ I
  have :=P.off _ J
  exact sides _ I J K P.ab P.ac P.bc (by omega) (by omega)

theorem nine_gain (G:Ferry.Stage z f) (W:Orchard.Mixed 3 f)
    (S:Solid 3 2 ((f ∘ put i) ∘ put o) A) (U:Roomy 3 3 8 (child z i) (f ∘ put i) A):
    Gain 2 4 (localz z i o) (localf f i o) A:=by
  have H:=(G.good.restrict i).restrict o
  have X:=G.deep W S
  have Y:=U.down (G.good.restrict i).lip (v:=2) (by decide) o
  have D:Silent 3 1 4 (localz z i o):=by
    apply spareChain H
    intro d T
    refine ⟨1,one_ne_zero,fun x K=>?_⟩
    by_cases J:d=3
    · subst d
      exact lt_of_le_of_lt (Y 1 one_ne_zero x K (S x K)) (by decide)
    rw [X x K d (by omega) 1 one_ne_zero]
    decide
  exact ⟨fun x K _ y L _=>D.decide_more (by decide) H 0 x K y L (by simp),
    fun l=>⟨fun x K _ y L _=>(D.down H.lip l).decide_more
      (by decide) (H.restrict l) 0 x K y L (by simp),fun _=>trivial⟩⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Forest
