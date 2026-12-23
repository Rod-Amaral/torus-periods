import TorusFiveArborBranchRayPeakRise
namespace Torus.Pencil.Arbor.Depth.BranchRay.Peak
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


theorem table (H:Feasible 3 2 (n+1) z) (T:Tint 3 2 (d+1) z g)
    (Q:∀j u:F,3≤matrix g 1 j u→groupSize 3 2 g u≤3):
    Matrix.label (fun u=>groupSize 3 2 g u)∈Matrix.labels ∧
    (∀j u:F,matrix g 1 j u≤2) ∧
    (∀u:F,4≤groupSize 3 2 g u → ∃j:F,matrix g 1 j u=2 ∧ Both (matrix g 1) j u):=by
  obtain ⟨a,b,K⟩:=row_data H T
  have U:=Matrix.rows (a 0) (a 1) (a 2) (b 0) (b 1) (b 2)
  rw [tri_eta,tri_eta] at U
  dsimp only at U
  have L (j u:F):count (a j) (b j) u=matrix (g) 1 j u:=
    congrFun (congrFun K.symm j) u
  simp only [←K,L] at U
  have V:(fun u=>groupSize 3 2 g u)=sumcol (matrix g 1):=funext (matrix_sum g 1)
  simp_rw [matrix_sum g 1]
  apply U
  intro j u I
  refine ⟨Matrix.rays_bound H T I one_ne_zero,Matrix.rays_bound H T I (by decide),?_⟩

  intro L'
  rw [←matrix_sum]
  exact Q j u L'

theorem top (K:Matrix.label (fun u=>groupSize 3 2 g u)∈Matrix.labels):
    ∃u:F,5≤groupSize 3 2 g u ∨
      (groupSize 3 2 g u=4 ∧ ∃v:F,v≠u ∧ groupSize 3 2 g v=4):=by
  have P:∀k∈Matrix.labels,∃u:F,5≤digit k u ∨
      (digit k u=4 ∧ ∃v:F,v≠u ∧ digit k v=4):=by decide
  obtain ⟨u,Q⟩:=P _ K
  simp_rw [digit_label _ (col_sum g 2)] at Q
  exact ⟨u,Q⟩

theorem weak (H:Feasible 3 2 10 z) (T:Tint 3 2 3 z g)
    (Z:Room 3 1 3 z):∃y<3^2,5≤need 2 3 4 z y:=by
  by_cases K:∃i u:F,3≤matrix g 1 i u
  · obtain ⟨i,u,U⟩:=K
    have S:Solid 3 1 (g ∘ put i) u:=Groups.enough U
    have P:Prefix 3 1 3 (child z i):=
      fun x X y Y=>((T.down H.lip i).diff X Y).mp ((S _ X).trans (S _ Y).symm)
    obtain ⟨y,Y,L⟩:=triple (H.restrict i) P (drop_room H.lip Z i)
    have D:=price_step H.lip (agree_digit T u) (i:=i) Y (S _ Y) 3
    rw [full_size S] at D
    refine ⟨_,put_lt i Y,?_⟩
    norm_num at D;omega
  push Not at K
  obtain ⟨Q,_,V⟩:=table H T (fun i u L=>((K i u).not_ge L).elim)
  obtain ⟨u,M⟩:=top Q
  have L:4≤groupSize 3 2 g u:=by rcases M with M|⟨M,_⟩ <;> omega
  obtain ⟨i,E,F₁⟩:=V _ L
  obtain ⟨y,Y,C,A₁⟩:=pay_two (H.restrict i).lip (pair_rise H T F₁) E
  have D:=price_step H.lip (agree_digit T u) (i:=i) Y C 3
  unfold matrix at E
  refine ⟨_,put_lt i Y,?_⟩
  norm_num only [Nat.reduceAdd] at D
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Peak
