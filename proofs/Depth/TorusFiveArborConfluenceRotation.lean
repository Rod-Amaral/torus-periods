import TorusFiveArborConfluenceBounds
namespace Torus.Pencil.Arbor.Depth.Confluence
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

theorem normalize (G:Bank z g):∃f:ℕ→F,Bank z f ∧ 12≤matrix f 3 0 0:=by
  obtain ⟨A,E⟩:=Peak.getHigh (matrix (g ∘ put (0:F)) 2)
  have V:=(Zebra.minimum (G.basin 0)).1
  rw [E,Zebra.col g] at V
  let f (x:ℕ):=g x-A
  refine ⟨f,⟨G.good,?_,G.budget⟩,?_⟩
  · intro x X y Y
    apply Int.ModEq.trans (G.color x X y Y)
    rw [pow_succ]
    apply Int.ModEq.mul_left'
    rw [←ZMod.intCast_eq_intCast_iff]
    simp [f]
  simpa only [matrix,groupSize,Function.comp_apply,f,sub_eq_zero] using V

theorem admissible (G:Bank z g) (i:F):Zebra.code (matrix g 3 i)∈marks:=by
  have K:=G.basin i
  have V:=Zebra.minimum K
  have W:=(K.profile (Summit.mixed K)).1
  have J:Zebra.code (matrix g 3 i)∈Zebra.codes:=by
    simp only [High,Low,Zebra.col] at V W
    exact Zebra.code_in (col_sum _ 3) V.1 V.2 W
  have D:Zebra.entry (Zebra.code (matrix g 3 i))=matrix g 3 i:=
    funext (Zebra.code_entry _ (col_sum (g ∘ put i) 3))
  by_cases Q:High (matrix (g ∘ put i) 2)≤12
  · have L:=Screen.small K Q
    have H:=le_antisymm Q V.1
    simp only [High,Low,Zebra.col] at L H
    exact mark_in _ J (by rw [D];exact H) (by rw [D];exact L)
  simp only [High,Zebra.col] at Q
  apply mark_large _ J
  rw [D]
  unfold Zebra.top
  omega

theorem shaped (G:Bank z g) (Q:12≤matrix g 3 0 0) (Y:∀a∈heads,test a):
    (∀i u:F,matrix g 3 i u=matrix g 3 0 u) ∧ Zebra.top (matrix g 3 0)=12:=by
  let M:=matrix g 3
  have V (v:F):M v 0+M v 1+M v 2=27:=col_sum _ _
  have E:Survey.sample (Zebra.code (M 0)) (Zebra.code (M 1)) (Zebra.code (M 2))=M:=by
    funext i u
    rcases Torus.Pencil.Trio.cases3 i with rfl|rfl|rfl <;>
      simp [Survey.sample,Zebra.code_entry _ (V _),show (2:F)≠0 by decide,show (2:F)≠1 by decide]
  have C:Zebra.code (M 0)∈heads:=
    head_in _ (admissible G 0) (by rw [Zebra.code_entry _ (V 0)];exact Q)
  have W:criterion M:=by
    have H:=Y _ C _ (admissible G 1) _ (admissible G 2)
    rwa [E] at H
  exact W (dominant G) (fun _ _ X=>⟨Matrix.rays_bound G.good G.color X one_ne_zero,
    Matrix.rays_bound G.good G.color X (by decide:(2:F)≠0)⟩) (no_twins G)

end Torus.Pencil.Arbor.Depth.Confluence
