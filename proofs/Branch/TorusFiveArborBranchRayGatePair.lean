import TorusFiveArborBranchRayGateBright
namespace Torus.Pencil.Arbor.Depth.BranchRay.Gate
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

theorem Bright.center (G:Bright z f i A B r):
    matrix (mark 3 z f A B) 3 i 0<matrix f 3 i A:=by
  by_contra! L
  obtain ⟨l,h,I,J,K⟩:∃l h:F,i≠l ∧ i≠h ∧ l≠h:=
    ⟨i+1,i-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) i⟩
  have E:matrix f 3 i A=27:=full_size G.core
  have U:=sum_total f 3 A I J K
  have V:=sum_total (mark 3 z f A B) 3 0 I J K
  norm_num only [Nat.reduceAdd] at U V
  have D:=G.low
  by_cases W:matrix (mark 3 z f A B) 3 l 0<matrix f 3 l A
  · have :=same_part G I.symm W
    omega
  have :=same_part G J.symm (by omega)
  omega

theorem Bright.other (G:Bright z f i A B r) (I:i≠l):
    ¬Solid 3 3 (f ∘ put l) A:=by
  intro S
  have E:matrix f 3 l A=27:=full_size S
  have P:63≤groupSize 3 4 (mark 3 z f A B) 0+13:=G.card.trans G.high
  by_cases L:matrix (mark 3 z f A B) 3 l 0<matrix f 3 l A
  · obtain ⟨h,J,K⟩:=Torus.Pencil.Trio.other I
    have :=same_part G I G.center
    have :=same_part G I.symm L
    have :=same_part G K.symm G.center
    have V:=sum_total (mark 3 z f A B) 3 0 I K.symm J.symm
    have D:=sum_total f 3 A I K.symm J.symm
    norm_num only [Nat.reduceAdd] at V D
    have :=next15 G.grid G.core K.symm
    have F₁:matrix f 3 i A=27:=full_size G.core
    omega
  have :=same_part G I G.center
  have :=G.low
  omega

theorem Bright.pair (G:Bright z f i A B r) (I:i≠l) (J:i≠h) (K:l≠h):
    ∃C D:F,Pair81 z f i l h A C D:=by
  have U:=G.other I
  unfold Solid at U
  push Not at U
  obtain ⟨x,X,L⟩:=U
  let C:=f (put l x)
  have D:A≠C:=Ne.symm L
  obtain ⟨Y,V,N⟩:=Torus.Pencil.Trio.other D
  have P:0<matrix f 3 l C:=Wave.present_iff.mp ⟨x,X,rfl⟩
  have E:=G.grid.single (by decide) G.core I D N.symm V.symm P J K
  have W:=total f 3 h D N.symm V.symm
  have Z:matrix f 3 h A<27:=lt_of_not_ge (fun T=>G.other J (Groups.enough T))
  norm_num only [Nat.reduceAdd] at E
  exact ⟨C,Y,G.grid,I,J,K,D,N.symm,V.symm,G.core,P,by omega⟩

theorem Bright.six (G:Bright z f i A B r) (I:i≠l):18≤matrix f 3 l A:=by
  obtain ⟨h,K,J⟩:=Torus.Pencil.Trio.other I
  obtain ⟨_,_,P⟩:=G.pair I J.symm K.symm
  exact (left_count P 0).1

end Torus.Pencil.Arbor.Depth.BranchRay.Gate
