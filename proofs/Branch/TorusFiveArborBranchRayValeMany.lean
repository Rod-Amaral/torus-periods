import TorusFiveArborBranchRayValePlate
namespace Torus.Pencil.Arbor.Depth.BranchRay.Vale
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
open Torus.Pencil.Arbor.Depth.BranchRay.Zebra
variable {C:F}
variable {α₀ β₀ χ₀ : ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Prism


theorem Bank.no_pair (G:Bank z g) (N:A≠B) (J:41≤groupSize 3 4 g A)
    (Q:∀i:F,matrix g 3 i A+matrix g 3 i B=27):False:=by
  have K (i:F):13≤matrix g 3 i A ∧ 13≤matrix g 3 i B:=by
    have :=G.upper i A;have :=G.upper i B;have :=Q i
    omega
  obtain ⟨i,U⟩:∃i:F,14≤matrix g 3 i A:=by
    by_contra! L
    rw [matrix_sum g 3] at J
    have :=L 0;have :=L 1;have :=L 2
    unfold sumcol at J
    omega
  have Z (r:F) (R:r≠0):13≤Matrix.rays (matrix g 3) i A r:=by
    rcases (show ∀A B r:F,A≠B → r≠0 → A+r=B ∨ A-r=B by decide) A B r N R with E|E
    · rw [Matrix.rays,E];exact (K _).2.trans (Nat.le_add_right _ _)
    rw [Matrix.rays,E];exact (K _).2.trans (Nat.le_add_left _ _)
  have D:=G.cell (K i).1 Z
  obtain ⟨x,X,C,V⟩:=D.bill
  have L (r:F) (R:r≠0):14≤Flow.toll 3 4 z (put i x) 4 r:=by
    by_cases E:14≤matrix g 3 0 A
    · exact G.occupied A R (fun j=>Nat.lt_of_lt_of_le (by decide:0<13) (K j).2) N E
        (put_lt i X)
    exact G.occupied B R (fun j=>Nat.lt_of_lt_of_le (by decide:0<13) (K j).1) N.symm
      (by have :=Q 0;omega) (put_lt i X)
  have F₁:=G.spent X (i:=i) (A:=A) C
  have :=L 1 one_ne_zero;have :=L 2 (by decide)
  change matrix g 3 i A+(if matrix g 3 i A=12 then 11 else 13)≤_ at V
  rw [ite_eq_right (by omega)] at V
  omega

theorem Bank.many (G:Bank z g):Many 4 g:=by
  by_contra K
  unfold Many at K
  push Not at K
  obtain ⟨A,U⟩:=K
  have V:Binary 4 g (A+1) (A-1):=fun _ X=>
    (show ∀u v:F,u≠v → u=v+1 ∨ u=v-1 by decide) _ _ (U _ X)
  have N:A+1≠A-1:=(show ∀a:F,a+1≠a-1 by decide) _
  have W:=V.total N
  norm_num only [Nat.reducePow] at W
  by_cases L:41≤groupSize 3 4 g (A+1)
  · exact G.no_pair N L (fun i=>(V.down i).total N)
  exact G.no_pair N.symm (by omega) (fun i=>(V.swap.down i).total N.symm)

theorem Bank.positive (G:Bank z g) (u:F):0<groupSize 3 4 g u:=by
  obtain ⟨x,X,U⟩:=G.many u
  exact card_pos.mpr ⟨_,mem_filter.mpr ⟨mem_range.mpr X,U⟩⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Vale
