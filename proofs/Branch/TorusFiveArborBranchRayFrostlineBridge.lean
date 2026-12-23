import TorusFiveArborBranchRayFrostlineVisible
namespace Torus.Pencil.Arbor.Depth.BranchRay.Frostline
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

theorem free_tip (V:5≤groupSize 3 2 f A)
    (Q:∀l:F,¬3≤matrix f 1 l A) (j B:F):¬3≤matrix f 1 j B:=by
  intro S
  by_cases K:A=B
  · subst B;exact Q _ S
  have E:matrix f 1 j A=0:=by
    by_contra! L
    have H:Solid 3 1 (f ∘ put j) B:=Groups.enough S
    unfold matrix groupSize at L
    obtain ⟨x,X⟩:=card_pos.mp (Nat.pos_of_ne_zero L)
    obtain ⟨Y,C⟩:=mem_filter.mp X
    exact K (C.symm.trans (H _ (mem_range.mp Y)))
  rw [row_sum (i:=j) 1 f A zero_ne_one] at V
  have :=Q (j+1);have :=Q (j-1)
  unfold matrix at *
  omega

theorem across (G:Layer 2 4 6 z f) (W:Orchard.Mixed 2 f)
    (U:5≤matrix f 2 h A)
    (L:4≤Matrix.rays (matrix f 2) h A 1) (M:4≤Matrix.rays (matrix f 2) h A 2):
    PartialPrefix 3 2 3 (child z h) (f ∘ put h) A:=by
  by_cases E:∃o:F,3≤matrix (f ∘ put h) 1 o A
  · obtain ⟨o,S⟩:=E
    exact (G.join_three W (i:=h) (l:=o) (A:=A) (Groups.enough S) ⟨by omega,by omega⟩).1
  push Not at E
  have H:=G.down W h
  have B:=Peak.table H.good H.tint (by
    intro j u F₁
    exact ((free_tip U (by intro l;have:=E l;omega) j u) F₁).elim)
  obtain ⟨o,D,Q⟩:=B.2.2 A (lt_of_lt_of_le (by decide:4<5) U).le
  have P:=Peak.pair_rise H.good H.tint Q
  unfold matrix at D
  apply Peak.gather H.good.lip (agree_digit H.tint A) P (by omega)
  intro r R x X C
  have Y:=Peak.limit G.good G.tint (i:=h) (A:=A) R X C
  norm_num only [Nat.reducePow,Nat.reduceAdd] at Y ⊢
  rcases (show ∀r:F,r≠0 → r=1 ∨ r=2 by decide) r R with rfl|rfl <;>omega

end Torus.Pencil.Arbor.Depth.BranchRay.Frostline
