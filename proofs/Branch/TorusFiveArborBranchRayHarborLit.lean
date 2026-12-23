import TorusFiveArborBranchRayHarborPanel
namespace Torus.Pencil.Arbor.Depth.BranchRay.Harbor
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

theorem Panel.bright (P:Panel z f A B C) (Y:9<matrix f 4 i B)
    (Q:∀l:F,i≠l→0<matrix f 4 l B) : False:=by
  obtain ⟨l,h,I,J,K⟩:∃l h:F,i≠l ∧ i≠h ∧ l≠h:=
    ⟨i+1,i-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) i⟩
  have E (l V:F) (I:i≠l) (U:V≠C):0<matrix f 4 l V:=by
    rcases (show ∀a b c d:F,a≠b→a≠c→b≠c→d=a∨d=b∨d=c by decide)
      A B C V P.ab P.ac P.bc with rfl|rfl|rfl
    · have :=P.sum l
      have :=P.ceiling l
      omega
    · exact Q _ I
    exact False.elim (U rfl)
  have L (V r:F) (R:r≠0):0<Matrix.rays (matrix f 4) i V r:=by
    rw [Matrix.rays]
    by_cases D:V+r=C
    · have Z:V-r≠C:=by rw [←D];exact (show ∀v t:F,t≠0→v-t≠v+t by decide) V r R
      exact Nat.add_pos_right _ (E (i-1) _ (Ne.symm (by simp)) Z)
    exact Nat.add_pos_left (E _ _ (by simp) D) _
  have H:=P.grid.good
  have M (U:F):Roomy 4 3 26 (child z i) (f ∘ put i) U:=by
    intro r R x X C
    have V:=Peak.limit H P.grid.tint R (i:=i) (A:=U) X C
    have :=L U r R
    norm_num only [Nat.reducePow,Nat.reduceAdd] at V
    omega
  have W (U r:F) (R:r≠0):Ray 4 3 (child z i) (f ∘ put i) U r:=
    Gulf.proj H P.grid.tint R (L _ _ R)
  have T:Curtain 2 12 4 (child z i) (f ∘ put i):=by
    refine ⟨P.plane Y,?_,?_⟩
    · intro U d D Y
      rw [show d=3 by omega]
      exact ⟨1,one_ne_zero,fun x X C=>lt_of_le_of_lt (M U 1 one_ne_zero x X C) (by decide)⟩
    intro U d D Y
    rw [show d=3 by omega]
    exact ⟨1,one_ne_zero,W U 1 one_ne_zero⟩
  obtain ⟨x,X,D,F₁⟩:=Gulf.pay54 T (P.major Y) (M A) (W A)
  have V:=Groups.price_step H.lip (agree_digit P.grid.tint A) (i:=i) X D 3
  have N:=P.grid.budget.three (put_lt i X)
  have :=P.ceiling l
  have :=P.ceiling h
  have :=P.sum l
  have :=P.sum h
  rw [sum_total _ _ _ I J K] at V
  unfold matrix at *
  norm_num only [Nat.reducePow,Nat.reduceAdd] at *
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Harbor
