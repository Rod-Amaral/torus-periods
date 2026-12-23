import TorusFiveArborBranchRayFernExtremes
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
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
open Torus.Pencil.Arbor.Depth.BranchRay.Zebra
variable {M₁:F→F→ℕ}
open Torus.Chain.Canopy.Last


structure Deviant (z:ℕ→ℤ) (f:ℕ→F) (A:F) (n:ℕ):Prop where
  good:Feasible 3 3 n z
  color:Tint 3 3 2 z f
  openTips:OpenTips 2 f
  full:groupSize 3 3 f A=18
  shade:∃r:F,r≠0 ∧ Screened 2 3 z f A r
  different:¬PartialPrefix 3 3 4 z f A

theorem Deviant.missing (G:Deviant z f A n):
    ∃i:F,¬PartialPrefix 3 2 3 (child z i) (f ∘ put i) A:=by
  by_contra! R
  apply G.different
  obtain ⟨r,R₁,S⟩:=G.shade
  have K (l:F):matrix f 2 l A=6:=G.openTips.level G.full l
  exact S.uniform R₁ G.good (agree_digit G.color A)
    (fun l=>by rw [K];decide) (fun l=>stripe_whole G.good.lip (R l) (by rw [K];decide))

theorem Deviant.minority (G:Deviant z f A n) (O:A≠B):4≤groupSize 3 3 f B:=by
  obtain ⟨i,W⟩:=G.missing
  obtain ⟨l,h,I,J,K⟩:∃l h:F,i≠l ∧ i≠h ∧ l≠h:=by
    exact ⟨i+1,i-1,by simp,Ne.symm (by simp),(show ∀i:F,i+1≠i-1 by decide) _⟩
  obtain ⟨C,Z,Y⟩:=Torus.Pencil.Trio.other O
  have N:0<matrix f 2 i B:=tricolor Y.symm O Z (fun D=>W (G.openTips.binary_nine G.good G.color G.full D Y.symm))
  have D:=G.openTips.extremes G.good G.color G.full I J K O Y.symm Z.symm W
  rw [sizes,Braid.row _ I J K]
  unfold matrix at *
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Fern
