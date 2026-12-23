import TorusFiveArborBranchRayForestFive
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

theorem sides_at (M:F→F→ℕ)
    (I:i≠l) (J:i≠h) (K:l≠h) (U:A≠B) (V:A≠C) (Y:B≠C)
    (L:j≤M l B+M h C) (P:j≤M l C+M h B):
    ∀r:F,r≠0→j≤Matrix.rays M i A r:=by
  obtain ⟨r,R,D,Q⟩:=Lens.different3 i l h A B C I.symm J.symm K U V.symm Y.symm
  intro s N
  rcases (show ∀r s:F,r≠0→s≠0→s=r ∨ s= -r by decide) r s R N with rfl|rfl
  · rw [rays_ext _ I J K,←D,←Q,add_sub_cancel,add_sub_cancel]
    exact L
  rw [rays_ext _ I J K,
    show A+-r*(l-i)=C by
      rw [neg_mul,←D,←sub_eq_add_neg]
      exact (show ∀a b c:F,a≠b→a≠c→b≠c→a-(b-a)=c by decide) A B C U V Y,
    show A+-r*(h-i)=B by
      rw [neg_mul,←Q,←sub_eq_add_neg]
      exact (show ∀a b c:F,a≠b→a≠c→b≠c→a-(b-a)=c by decide) A C B V U Y.symm]
  exact P

theorem Panel5.absent (G:Panel5 z f) (P:Pattern (f ∘ put i) o A B C)
    (I:i≠l) (J:i≠h) (K:l≠h)
    (L:matrix f 4 l C+matrix f 4 h B=0):False:=by
  have E:matrix f 4 i A=33:=(total4 P).1
  have D:matrix f 4 i B=48:=(total4 P).2.1
  have Z:=total f 4 l P.ab P.ac P.bc
  have R:=total f 4 h P.ab P.ac P.bc
  have :=G.bound l A
  have :=G.bound l B
  have :=G.bound h A
  have U:=pair_bound G.good G.tint J.symm K.symm I P.bc.symm P.ac.symm P.ab.symm (by omega)
  have V:=pair_bound G.good G.tint I J K P.ab P.ac P.bc (by omega)
  have :=G.second P I J K (sides_at _ I J K P.ab.symm P.bc P.ac (by omega) (by omega))
  omega

theorem Panel5.impossible (G:Panel5 z f) (P:Pattern (f ∘ put i) o A B C):False:=by
  obtain ⟨l,h,I,J,K⟩:∃l h:F,i≠l ∧ i≠h ∧ l≠h:=
    ⟨i+1,i-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) i⟩
  have L:=G.first P I J K (sides _ I J K P.ab P.ac P.bc
    (by rw [add_comm];exact Nat.pos_of_ne_zero (G.absent P J I K.symm))
    (Nat.pos_of_ne_zero (G.absent P I J K)))
  have E:matrix f 4 i A=33:=(total4 P).1
  have Z:=total f 4 l P.ab P.ac P.bc
  have R:=total f 4 h P.ab P.ac P.bc
  have :=G.bound l B
  have :=G.bound l C
  have :=G.bound h B
  have :=G.bound h C
  have U:=pair_bound G.good G.tint J.symm K.symm I P.ac.symm P.bc.symm P.ab (by omega)
  have V:=pair_bound G.good G.tint I.symm K J P.ac.symm P.bc.symm P.ab (by omega)
  have :=G.second P I J K (sides_at _ I J K P.ab.symm P.bc P.ac (by omega) (by omega))
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Forest
