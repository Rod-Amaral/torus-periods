import TorusFiveArborBranchRayGatePair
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

theorem Bright.equal (G:Bright z f i A B r) (I:i≠l):
    matrix (mark 3 z f A B) 3 l 0=matrix f 3 l A:=by
  obtain ⟨h,K,J⟩:=Torus.Pencil.Trio.other I
  obtain ⟨_,_,P⟩:=G.pair I J.symm K.symm
  have E:matrix f 3 i A=27:=full_size G.core
  have U:=sum_total f 3 A I J.symm K.symm
  have V:=sum_total (mark 3 z f A B) 3 0 I J.symm K.symm
  norm_num only [Nat.reduceAdd] at U V
  have :=G.six I
  have :=G.six J.symm
  have :=G.high
  have :=mark_le f A B i z
  have :=mark_le f A B h z
  apply le_antisymm (mark_le _ _ _ _ _)
  by_contra! L
  have Z:matrix f 3 l A=18:=by
    have :=same_part G I G.center
    have :=same_part G I.symm L
    have :=same_part G J.symm G.center
    have T:Ferry.Stage z f:=⟨G.grid.good,G.grid.tint,G.grid.budget⟩
    have :=T.triple l A
    omega
  obtain ⟨C,N⟩:=stripe_whole G.grid.good.lip (clear P Z) (by omega)
  rw [part_count] at L
  have Y:0<stripe 3 f (tint 3 3 z) A l B:=by
    rw [←part_count]
    omega
  obtain ⟨x,X,D,M⟩:=stripe_point Y
  have H:=stripe_eq N X D
  rw [←M,H,N] at L
  exact lt_irrefl _ L

theorem Bright.no9 (G:Bright z f i A B r) (I:i≠l)
    (S:Solid 3 2 ((f ∘ put l) ∘ put o) A):False:=by
  obtain ⟨h,K,J⟩:=Torus.Pencil.Trio.other I
  have Q:=leak G.grid I J.symm K.symm G.core (G.other J.symm) (G.other I)
    (le_trans (by decide:10≤18) (G.six J.symm)) S
  have E:=G.equal I
  rw [part_count] at E
  have P:=aligned G.grid.good.lip (agree_digit G.grid.tint A) E
  apply Q
  apply quiet_prefix ((G.grid.good.restrict l).restrict o).lip
  intro x X y Y
  have L:=P _ (put_lt o X) (S _ X) _ (put_lt o Y) (S _ Y)
  rw [dy (G.grid.good.restrict l).lip,pow_succ'] at L
  exact (mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)≠0)).mp L

theorem Bright.off (G:Bright z f i A B r) (I:i≠l):
    matrix f 3 l A=18:=by
  apply le_antisymm _ (G.six I)
  have T:Ferry.Stage z f:=⟨G.grid.good,G.grid.tint,G.grid.budget⟩
  by_contra! D
  obtain ⟨_,_,S⟩:=T.heavy D
  exact G.no9 I S

theorem Bright.count (G:Bright z f i A B r):groupSize 3 4 f A=63:=by
  obtain ⟨l,h,I,J,K⟩:∃l h:F,i≠l ∧ i≠h ∧ l≠h:=
    ⟨i+1,i-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) i⟩
  have E:matrix f 3 i A=27:=full_size G.core
  rw [sum_total _ _ _ I J K,E,G.off I,G.off J]

end Torus.Pencil.Arbor.Depth.BranchRay.Gate
