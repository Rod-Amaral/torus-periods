import TorusFiveArborBranchRayThicketPath
namespace Torus.Pencil.Arbor.Depth.BranchRay.Thicket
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


theorem select (G:Quorum.Scale 243 D₀):
    ∃A B C:F,A≠B ∧ A≠C ∧ B≠C ∧ D₀.win C=0 ∧ 243<2*D₀.win A:=by
  obtain ⟨C,Q⟩:∃C:F,D₀.win C=0:=by
    by_contra! R
    exact R 2 (G.few 0 1 2 (by decide) (by decide) (by decide)
      (Nat.pos_of_ne_zero (R _)) (Nat.pos_of_ne_zero (R _))).1
  let A:=C+1
  let B:=C-1
  have E:A≠B:=(show ∀C:F,C+1≠C-1 by decide) C
  have Y:A≠C:=by simp [A]
  have Z:B≠C:=by simp [B]
  have K:=G.mass
  rw [Braid.row _ E Y Z,Q] at K
  by_cases P:243<2*D₀.win A
  · exact ⟨A,B,C,E,Y,Z,Q,P⟩
  exact ⟨B,A,C,E.symm,Z,Y,Q,by omega⟩

theorem Tight.fit (P:Tight 3 f) (H:Feasible 3 6 n z) (T:Tint 3 6 5 z f)
    (Q:OpenTips 5 f) (O:A≠B):Fit 5 6 z f A:=by
  obtain ⟨L,G⟩:=ready243.rows H T Q
  apply Fit.join H.lip
  intro i
  have J:(L i).win A<3^4:=by
    rcases lt_or_eq_of_le ((G i).most A) with K|K
    · exact K
    have W:=G.uniform K
    have :=(P.down i).bound A
    norm_num at W this ⊢
    omega
  apply ((G i).fit A J).raise
  intro r R x X C
  have V:Visible 3 5 f i A:=by
    apply Visible.of_common O
    intro l _
    obtain ⟨y,Y⟩:=card_pos.mp ((P.down l).live B)
    obtain ⟨U,D⟩:=mem_filter.mp Y
    exact ⟨y,mem_range.mp U,D⟩
  obtain ⟨l,E,w,W,D⟩:=V r R
  have E₁:0<groupSize 3 5 (f ∘ put l) (f (put l w)):=card_pos.mpr
    ⟨w,mem_filter.mpr ⟨mem_range.mpr W,show f (put l w)=f (put l w) from rfl⟩⟩
  have K:=anchor_count T (i:=i) X C E (r:=r) (A:=A) (U₀:=f (put l w)) (by linear_combination -D)
  have L₁:=load_any (d:=5) H.free (put_lt i X) R
  rw [load_step H.lip] at L₁
  norm_num at L₁ ⊢;omega

theorem Tight.impossible (P:Tight 3 f) (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (Q:OpenTips 5 f):False:=by
  obtain ⟨D,G,_⟩:=model729 H T Q
  obtain ⟨A,B,C,O,Y,Z,X,W⟩:=select G.scale
  have V:=P.path Q H T G O Y Z X W (by decide)
  have K:=Canopy.bound729 H (V.2 (Wind.root (P.fit H T Q O)))
  have :=V.1.1
  norm_num at this
  omega

theorem high729 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f) (Q:¬ConstantClass 6 5 f):
    ∃i l h A:F,14≤groupSize 3 3 (((f ∘ put i) ∘ put l) ∘ put h) A:=by
  by_contra! R
  have P:Tight 3 f:=fun i l h A=>Nat.le_of_lt_succ (R i l h A)
  exact P.impossible H T Q

end Torus.Pencil.Arbor.Depth.BranchRay.Thicket
