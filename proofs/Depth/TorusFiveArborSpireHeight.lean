import TorusFiveArborSpireCoverage
namespace Torus.Pencil.Arbor.Depth.Spire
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
open Torus.Pencil.Arbor.Depth.BranchRay
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
open Torus.Pencil.Arbor.Depth.Sheaf
open Torus.Pencil.Arbor.Depth.Reciprocal
open Torus.Pencil.Arbor.Depth.Survey
open Torus.Pencil.Arbor.Depth.Screen
open Torus.Pencil.Arbor.Depth.BranchRay.Vale
open Torus.Pencil.Arbor.Depth.BranchRay.Prism
open Zebra (pocket pocket_info pocket_size track)
variable {C₀: F} {j₀ D₀ : ℕ}
open Torus.Pencil.Arbor.Depth.Confluence
variable {C₁:F} {k₁ k₂:ℕ}

variable {E:F→ℕ}
open Torus.Pencil.Arbor.Depth.Orchard
open Torus.Pencil.Arbor.Depth.Jetty
variable {N₀ T₀ K₀ B₀:ℕ}

theorem ceiling27 (G:Layer 5 b D z f) (K:5<D) (V:Broad f)
    (M:12≤groupSize 3 3 (((f ∘ put i) ∘ put l) ∘ put h) A)
    (P:Pressure 3 D 42 (child (child (child z i) l) h) (((f ∘ put i) ∘ put l) ∘ put h) A):False:=by
  have W:=G.down (plenty_mixed (k:=17) V.outer) i
  have U:=W.down (plenty_mixed (k:=5) (V.inner i)) l
  have Q:=step_up U (by omega) P M (fun j=>V i l j A) (by decide) (by decide)
  exact ceiling729 G K V Q.1 Q.2

theorem block729 (G:Layer 5 b D z f) (K:5<D) (V:Broad f) (P:MarginAt 5 D z f A)
    (i l h:F):
    let g:=((f ∘ put i) ∘ put l) ∘ put h
    let v:=child (child (child z i) l) h
    Layer 2 (b+1+1+1) D v g ∧ MarginAt 2 D v g A ∧
      (12≤groupSize 3 3 g A → ¬Pressure 3 D 42 v g A):=by
  have W:=G.down (plenty_mixed (k:=17) V.outer) i
  have U:=W.down (plenty_mixed (k:=5) (V.inner i)) l
  have L:=step_margin G P (plenty_both (k:=17) V.outer i A)
  have Q:=step_margin W L (plenty_both (k:=5) (V.inner i) l A)
  exact ⟨U.down (plenty_mixed (k:=1) (V i l)) h,
    step_margin U Q (plenty_both (k:=1) (V i l) h A),
    fun M H=>ceiling27 G K V M H⟩

def Restriction (g:ℕ→F) (A:F):Prop:=
  ∀i l:F,Peak.Both (matrix g 2) i A → matrix g 2 i A=6 →
    Solid 3 1 ((g ∘ put i) ∘ put l) A → (∃j:F,matrix g 2 j A<3)

theorem restrict729 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f) (V:Broad f)
    (Q:Mixed9 f) (i l h A:F):Restriction (((f ∘ put i) ∘ put l) ∘ put h) A:=by
  have P:MarginAt 5 6 z f A:=by intro d J W;omega
  obtain ⟨G,M,L⟩:=block729 (plant H T) (by decide) V P i l h
  intro j u R N S
  by_contra! J
  obtain ⟨K,Z⟩:=first_lift G (Q i l h) M R (by decide) N S J
  exact L K Z

end Torus.Pencil.Arbor.Depth.Spire
