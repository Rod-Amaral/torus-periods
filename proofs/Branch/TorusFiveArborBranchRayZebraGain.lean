import TorusFiveArborBranchRayZebraScore
namespace Torus.Pencil.Arbor.Depth.BranchRay.Zebra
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
open Torus.Pencil.Arbor.Depth.BranchRay.Route


theorem Side.single (G:Side z g r) (D:matrix g 3 i A=3) (j:F):
    matrix (g ∘ put i) 2 j A=1:=by
  have K:=three_labels (g ∘ put i) 3 A one_ne_zero
  have V:=three_labels ((g ∘ put i) ∘ put j) 2 A one_ne_zero
  have L₁:=G.form.1 i (A+1)
  have L₂:=G.form.1 i (A-1)
  change matrix g 3 i A+matrix g 3 i (A+1)+matrix g 3 i (A-1)=27 at K
  change matrix (g ∘ put i) 2 j A+matrix (g ∘ put i) 2 j (A+1)+matrix (g ∘ put i) 2 j (A-1)=9 at V
  have :=G.four (by omega:matrix g 3 i (A+1)=12) j
  have :=G.four (by omega:matrix g 3 i (A-1)=12) j
  omega

theorem Side.share (G:Side z g r)
    (Q:∀ρ:F,ρ≠0 → ∀x<3^4,load 4 5 ρ z x<12) (A:F):
    PartialPrefix 3 4 6 z g A:=by
  obtain ⟨i,D⟩:=G.heavy A
  apply Peak.gather G.good.lip (agree_digit G.color A) (G.deep D).1
  · exact show 0<matrix g 3 i A from by omega
  intro ρ R x X _
  change load 4 5 ρ z x<matrix g 3 i A
  rw [D];exact Q _ R _ X

theorem Side.gain (G:Side z g r)
    (Q:∀ρ:F,ρ≠0 → ∀x<3^4,load 4 5 ρ z x<12) (A:F):Gain 4 5 z g A:=by
  refine ⟨agree_digit G.color A,fun i=>?_⟩
  rcases G.form.1 i A with D|⟨D,_⟩
  · have K:PartialPrefix 3 3 5 (child z i) (g ∘ put i) A:=by
      intro x X C y Y E
      have W:=G.share Q A _ (put_lt i X) C _ (put_lt i Y) E
      rw [dy G.good.lip,pow_succ'] at W
      exact (mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)≠0)).mp W
    refine ⟨K,fun j=>⟨?_,fun h=>⟨?_,fun _=>trivial⟩⟩⟩
    · exact Route.unique (G.single D j).le _ _
    have W:groupSize 3 2 ((g ∘ put i) ∘ put j) A=1:=G.single D j
    rw [row_sum (i:=h) 1 _ _ zero_ne_one] at W
    apply Route.unique
    norm_num only [Nat.reduceAdd]
    omega
  exact G.deep D

end Torus.Pencil.Arbor.Depth.BranchRay.Zebra
