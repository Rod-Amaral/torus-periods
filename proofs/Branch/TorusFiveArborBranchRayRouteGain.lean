import TorusFiveArborBranchRayRouteChord
namespace Torus.Pencil.Arbor.Depth.BranchRay.Route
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
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Groups
variable {I J L P R₀ S U₀ V W Y:ZMod 3}
open Torus.Chain.Canopy.Last
variable {u₀ v₀ c₀ t₀ b₀ p₀:ℤ}
variable {E₀:F→F}
variable {I₀ J₀ L₀:ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {v₁:ℕ→ℤ}
variable {α β κ ι:F}
open Torus.Pencil.Arbor.Depth.BranchRay.Apex
variable {M:F→F→ℕ} {a₁ a₂ b₁ b₂:F→F}
variable {ρ I₁ L₁ α₁:ZMod p} {φ:ℕ→ZMod p}
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
variable {r' h₀ h₁ h₂ k₀ k₁ k₂ g₀ g₁ g₂ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Tile
variable {L₁' T₁ T₂ T₃ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Mesh
open Torus.Pencil.Arbor.Depth.BranchRay.Rim
open Torus.Pencil.Arbor.Depth.BranchRay.Peak
open Torus.Pencil.Arbor.Depth.BranchRay.Summit


theorem unique (U:groupSize 3 (m+1) f A≤1) (z:ℕ→ℤ) (D:ℕ):
    PartialPrefix 3 (m+1) D z f A:=by
  intro x X C y Y E
  have K:x=y:=card_le_one.mp U x (mem_filter.mpr ⟨mem_range.mpr X,C⟩) y
    (mem_filter.mpr ⟨mem_range.mpr Y,E⟩)
  rw [K,sub_self];exact dvd_zero _

theorem selected (G:Basin z g) (U:Good (matrix g 2)) (A:F):
    ∃i:F,4≤matrix g 2 i A ∧ groupSize 3 3 g A≤3*matrix g 2 i A ∧
      PartialPrefix 3 2 4 (child z i) (g ∘ put i) A:=by
  obtain ⟨i,r,R,D,K,E⟩:=U.1 A
  rw [matrix_sum g 2]
  refine ⟨i,D,K,?_⟩
  rcases E with E|E
  · exact G.tone (mixed G) D R E
  exact G.gate_tone (mixed G) R E

theorem share (G:Basin z g) (U:Good (matrix g 2)) (A:F) (Q:Peak.Below z g A):
    PartialPrefix 3 3 5 z g A:=by
  obtain ⟨i,D,K,T⟩:=selected G U A
  unfold matrix at D K
  apply Peak.gather G.good.lip (agree_digit G.color A) T (by omega)
  intro r R x X C
  have :=Q _ R _ X C
  norm_num only [Nat.reduceAdd]
  omega

theorem gain (G:Basin z g) (U:Good (matrix g 2)) (A:F) (Q:Peak.Below z g A):
    Gain 3 4 z g A:=by
  have W:=share G U A Q
  refine ⟨agree_digit G.color A,fun i=>?_⟩
  have T:PartialPrefix 3 2 4 (child z i) (g ∘ put i) A:=by
    intro x X C y Y E
    have D:=W _ (put_lt i X) C _ (put_lt i Y) E
    rw [dy G.good.lip,pow_succ'] at D
    exact (mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)≠0)).mp D
  refine ⟨T,fun j=>⟨?_,fun _=>trivial⟩⟩
  by_cases K:matrix g 2 i A≤1
  · have V:groupSize 3 2 (g ∘ put i) A≤1:=K
    rw [row_sum (i:=j) 1 _ _ zero_ne_one] at V
    apply unique
    norm_num only [Nat.reduceAdd]
    omega
  have P:Both (matrix g 2) i A:=(U.2 i A (by omega)).2
  apply trio_push (G.good.restrict i).lip T _ j
  intro r R x X C
  have L:=Peak.blocked G.good G.color P R X C
  norm_num at L;omega

theorem heavy (G:Shelf z g) (i:F):High (matrix (g ∘ put i) 2)=18:=by
  have K:=G.narrow i
  have H:=G.basin i
  have L:=H.limits (mixed H)
  by_contra D
  have F₁:Full (matrix (g ∘ put i) 2):=by
    simp [narrow] at K
    unfold Full
    omega
  exact rejects H F₁ (fun u=>gain H ((menu H).1 F₁) u (G.below i u))

end Torus.Pencil.Arbor.Depth.BranchRay.Route
