import TorusFiveArborBranchRayZebraCases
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


theorem pair_major (G:Basin z g) (Q:matrix g 2 i A=6) (h:F):
    matrix (g ∘ put i) 1 h A=2:=by
  change groupSize 3 2 (g ∘ put i) A=6 at Q
  have K (j:F):groupSize 3 1 ((g ∘ put i) ∘ put j) A≤2:=
    (G.table (mixed G) i).2.1 j A
  rw [row_sum (i:=h) _ _ _ zero_ne_one] at Q
  unfold matrix
  have :=K h;have :=K (h+1);have :=K (h-1);omega

theorem single (G:Basin z g) (Q:matrix g 2 i A=6) (N:B≠A) (h:F):
    matrix (g ∘ put i) 1 h B≤1:=by
  have J:=three_labels ((g ∘ put i) ∘ put h) 1 A (sub_ne_zero.mpr N)
  rw [add_sub_cancel] at J
  have :=pair_major G Q h
  unfold matrix at *
  norm_num only [pow_one] at J;omega

theorem one (G:Basin z g) (Q:sumcol (matrix g 2) A=18)
    (R:r≠0) (E:Source (matrix g 2) i A r) (X:x<3^2) (C:g (put i x)=A):
    load 2 3 r (child z i) x≤1:=by
  obtain ⟨l,B,I,N,D,V,L⟩:=E
  exact enough G.good G.color X C I R D (single G (((menu G).2 A Q).1 l) N) L V

theorem small (G:Basin z g) (A:F):sumcol (matrix g 2) A≠18:=by
  intro Q
  have U:=((menu G).2 A Q).1
  obtain ⟨i,P₁,P₂,S₁,S₂⟩:=(selection G).1 A Q
  obtain ⟨h,J,P⟩:=(G.table (mixed G) i).2.2 A (by rw [U];decide)
  have H:=G.good.restrict i
  have T:=G.color.down G.good.lip i
  have K:PartialPrefix 3 2 4 (child z i) (g ∘ put i) A:=by
    apply Peak.gather H.lip (agree_digit T A) (pair_rise H T P)
    · exact show 0<matrix (g ∘ put i) 1 h A from by omega
    intro r R x X C
    change load 2 3 r (child z i) x<matrix (g ∘ put i) 1 h A
    rw [J]
    rcases (show ∀r:F,r≠0 → r=1 ∨ r=2 by decide) r R with rfl|rfl
    · exact Nat.lt_succ_of_le (one G Q R S₁ X C)
    exact Nat.lt_succ_of_le (one G Q R S₂ X C)
  obtain ⟨y,Y,C,A₁⟩:=G.power (mixed G) (by rw [U i];decide) ⟨P₁,P₂⟩ K
  have Z:=price_step G.good.lip (agree_digit G.color A) (i:=i) Y C 3
  have V:=G.low _ (put_lt i Y)
  have D₁:groupSize 3 2 (g ∘ put i) A=6:=U i
  rw [U i] at A₁
  rw [matrix_sum g 2,Q,D₁] at Z
  norm_num only [Nat.reduceAdd] at Z;omega

end Torus.Pencil.Arbor.Depth.BranchRay.Zebra
