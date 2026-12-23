import TorusFiveArborBranchRayZebraShield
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


theorem row_min (Q:Focus z f A B i l r) (S:Solid 3 4 (f ∘ put h) A)
    (I:h≠i):153≤matrix f 4 (i+1) A+matrix f 4 (i-1) A:=by
  have K:h≠l:=by
    obtain ⟨y,Y,C⟩:=Q.trit
    intro N;subst h
    exact Q.node.ne ((S _ Y).symm.trans C)
  have V:matrix f 4 h A=81:=full_size S
  have U:72≤matrix f 4 l A:=by
    have :=(Q.node.binary.down l).total Q.node.ne
    have :=Q.cap
    unfold matrix;norm_num at *;omega
  rcases (show ∀i h l:F,l≠i → h≠i → h≠l →
    (h=i+1 ∧ l=i-1) ∨ (l=i+1 ∧ h=i-1) by decide) i h l Q.ne I K with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>omega

theorem rays_sum (M:F→F→ℕ) (i:F) (R:r≠0):
    Matrix.rays M i 0 r+Matrix.rays M i 1 r+Matrix.rays M i 2 r=
      (M (i+1) 0+M (i+1) 1+M (i+1) 2)+(M (i-1) 0+M (i-1) 1+M (i-1) 2):=by
  unfold Matrix.rays
  rcases (show ∀r:F,r≠0 → r=1 ∨ r=2 by decide) r R with rfl|rfl <;>
    simp only [zero_add,sub_self,show (0:F)-1=2 by decide,show (0:F)-2=1 by decide,
      show (1:F)+1=2 by decide,show (1:F)+2=0 by decide,
      show (2:F)+1=0 by decide,show (2:F)+2=1 by decide,
      show (2:F)-1=1 by decide,show (1:F)-2=2 by decide] <;>omega

theorem rays_min (Q:Focus z f A B i l r) (S:Solid 3 4 (f ∘ put h) A)
    (I:h≠i) (R:r'≠0) (u:F):45≤Matrix.rays (Route.table 4 5 z f A) i u r':=by
  have W:=rays_sum (Route.table 4 5 z f A) i R
  rw [table_size,table_size] at W
  have U:=row_min Q S I
  have K (v:F):Matrix.rays (Route.table 4 5 z f A) i v r'≤54:=by
    have E:=fence Q.node R i v
    dsimp only at E
    rw [Q.row] at E
    omega
  have :=K 0;have :=K 1;have :=K 2
  rcases Torus.Pencil.Trio.cases3 u with rfl|rfl|rfl <;>omega

end Torus.Pencil.Arbor.Depth.BranchRay.Zebra
