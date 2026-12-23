import TorusFiveArborBranchRayGulfPay
namespace Torus.Pencil.Arbor.Depth.BranchRay.Gulf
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

theorem Basin5.tricolor (G:Basin5 z f i o A) (Q:matrix f 4 h A=54)
    (I:i≠l) (J:i≠h) (K:l≠h) (B:F):0<matrix f 4 l B:=by
  obtain ⟨C,V,E⟩:=Torus.Pencil.Trio.other (show A≠A+1 by simp)
  have :=G.card
  have P:=G.small
  rw [sum_total _ _ _ I J K] at P
  have U (D:F) (Y:A≠D):2*matrix f 4 l D≤81:=far_opp G.grid (by decide) G.core I Y
  by_cases Z:A=B
  · subst B
    have :=U C E.symm
    have :=U (A+1) (by simp)
    have :=Ferry.total f 4 l (by simp:A≠A+1) E.symm V.symm
    omega
  obtain ⟨D,F₁,F₂⟩:=Torus.Pencil.Trio.other Z
  have :=U D F₂.symm
  have :=Ferry.total f 4 l Z F₂.symm F₁.symm
  omega

theorem Basin5.no54 (G:Basin5 z f i o A) (J:i≠h)
    (Q:matrix f 4 h A=54):False:=by
  obtain ⟨l,K,I⟩:=Torus.Pencil.Trio.other J
  have P:=G.tricolor Q I.symm J K
  have H:=G.grid.good
  have U:=G.plane Q
  have L (B r:F) (R:r≠0):0<Matrix.rays (matrix f 4) h B r:=by
    rw [rays_ext _ K.symm J.symm I]
    exact Nat.add_pos_left (P _) _
  have M (B:F):Roomy 4 3 26 (child z h) (f ∘ put h) B:=by
    intro r R x X C
    have E:=Peak.limit H G.grid.tint R (i:=h) (A:=B) X C
    have :=L B r R
    norm_num only [Nat.reducePow,Nat.reduceAdd] at E
    omega
  have W (B r:F) (R:r≠0):Ray 4 3 (child z h) (f ∘ put h) B r:=
    Gulf.proj H G.grid.tint R (L _ _ R)
  have T:Curtain 2 12 4 (child z h) (f ∘ put h):=by
    refine ⟨U,?_,?_⟩
    · intro B d D Y
      rw [show d=3 by omega]
      exact ⟨1,one_ne_zero,fun x X C=>lt_of_le_of_lt (M B 1 one_ne_zero x X C) (by decide)⟩
    intro B d D Y
    rw [show d=3 by omega]
    exact ⟨1,one_ne_zero,W B 1 one_ne_zero⟩
  obtain ⟨x,X,C,D⟩:=pay54 T Q (M A) (W A)
  have V:=Groups.price_step H.lip (agree_digit G.grid.tint A) (i:=h) X C 3
  have Y:=G.grid.budget.three (put_lt h X)
  have :=G.adjacent I.symm J K
  rw [sum_total _ _ _ I.symm J K] at V
  unfold matrix at *
  norm_num only [Nat.reducePow,Nat.reduceAdd] at *
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Gulf
