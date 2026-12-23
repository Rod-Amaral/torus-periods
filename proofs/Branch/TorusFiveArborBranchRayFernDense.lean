import TorusFiveArborBranchRayFernSeal
namespace Torus.Pencil.Arbor.Depth.BranchRay.Fern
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


theorem Limits.choice (G:Limits N L) (A:F) (P:0<(merge L).win A):
    ∃B C:F,A≠B ∧ A≠C ∧ B≠C ∧ (merge L).win C=0:=by
  have I:A≠A+1:=by simp
  have J:A≠A-1:=Ne.symm (by simp)
  have K:A+1≠A-1:=(show ∀A:F,A+1≠A-1 by decide) _
  by_cases Q:0<(merge L).win (A+1)
  · exact ⟨_,_,I,J,K,G.rules.omit I J K P Q⟩
  exact ⟨_,_,J,I,K.symm,by omega⟩

theorem Limits.parts (G:Limits N L) (O:A≠B) (Y:A≠C) (Z:B≠C)
    (Q:(merge L).win C=0) (i:F):
    (L i).win A+(L i).win B=N ∧ N≤(L i).seen A+(L i).seen C:=by
  have E:=(G.scale i).mass
  have F₁:=(G.scale i).total
  rw [Braid.row _ O Y Z,absent_row Q,add_zero] at E
  rw [Braid.row _ O Y Z] at F₁
  have :=(G.scale i).room B
  exact ⟨E,by omega⟩

theorem Limits.dense (G:Limits N L):Above (3*N) (merge L):=by
  intro A P
  obtain ⟨B,C,O,Y,Z,Q⟩:=G.choice A P
  obtain ⟨i,X⟩:=Quorum.winner P
  obtain ⟨l,h,I,J,K⟩:∃l h:F,i≠l ∧ i≠h ∧ l≠h:=by
    exact ⟨i+1,i-1,by simp,Ne.symm (by simp),(show ∀A:F,A+1≠A-1 by decide) _⟩
  have A₁:=G.parts O Y Z Q i
  have A₂:=G.parts O Y Z Q l
  have A₃:=G.parts O Y Z Q h
  have D₁:=G.above i A X
  have D₂:=G.above l A
  have D₃:=G.above h A
  have E₁:=G.rules.first i l h A B C I J K O Y Z X
  have E₂:=G.rules.first i h l A B C J I K.symm O Y Z X
  have E₃:=G.rules.first l h i A B C K I.symm J.symm O Y Z
  have E₄:=G.rules.first h l i A B C K.symm J.symm I.symm O Y Z
  simp only [merge,Braid.row _ I J K]
  by_cases L₁:0<(L l).win A <;> by_cases L₂:0<(L h).win A <;>omega

end Torus.Pencil.Arbor.Depth.BranchRay.Fern
