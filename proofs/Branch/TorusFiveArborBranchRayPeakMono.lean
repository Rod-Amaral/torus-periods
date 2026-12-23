import TorusFiveArborBranchRayPeakTight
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

theorem full_big (H:Feasible 3 2 10 z) (T:Tint 3 2 3 z g)
    (Z:Room 3 1 3 z) (E:∀x<3^2,need 2 3 4 z x<9):
    (∃y<3^2,6≤need 2 3 4 z y) ∧ (∀r:F,r≠0 → ∃y<3^2,2≤load 2 3 r z y):=by
  have K:∀i u:F,matrix g 1 i u≤2:=by
    intro i u
    by_contra! U
    have S:Solid 3 1 (g ∘ put i) u:=Groups.enough U
    have P:Prefix 3 1 3 (child z i):=
      fun x X y Y=>((T.down H.lip i).diff X Y).mp ((S _ X).trans (S _ Y).symm)
    obtain ⟨y,Y,L⟩:=triple (H.restrict i) P (drop_room H.lip Z i)
    have D:=price_step H.lip (agree_digit T u) (i:=i) Y (S _ Y) 3
    have A:3≤groupSize 3 2 g u:=by
      rw [row_sum (i:=i) 1 g u zero_ne_one,full_size S];norm_num
    have F₁:=E _ (put_lt i Y)
    rw [full_size S] at D
    norm_num at D;omega
  obtain ⟨⟨u,M⟩,Y₁⟩:=spread H T K Z
  refine ⟨?_,Y₁⟩
  obtain ⟨Q,_,V⟩:=table H T (fun i u L=>by have:=K i u;omega)
  obtain ⟨i,F₁,F₂⟩:=V u (by omega)
  obtain ⟨y,Y,C,A₁⟩:=pay_two (H.restrict i).lip (pair_rise H T F₂) F₁
  have D:=price_step H.lip (agree_digit T u) (i:=i) Y C 3
  unfold matrix at F₁
  refine ⟨_,put_lt i Y,?_⟩
  norm_num only [Nat.reduceAdd] at D
  omega

theorem Basin.restrict_full (G:Basin z g) (M:Mixed g) (S:Solid 3 2 (g ∘ put i) A):
    groupSize 3 3 g A≤9:=by
  by_contra! R
  have H:=G.good.restrict i
  have T:=G.color.down G.good.lip i
  have P:Prefix 3 2 3 (child z i):=
    fun x X y Y=>(T.diff X Y).mp ((S _ X).trans (S _ Y).symm)
  obtain ⟨w,W⟩:=P.tint
  have D (y:ℕ) (Y:y<3^2):groupSize 3 3 g A+3*need 2 3 4 (child z i) y≤36:=by
    have K:=price_step G.good.lip (agree_digit G.color A) (i:=i) Y (S _ Y) 3
    rw [full_size S] at K
    have L:=G.low _ (put_lt i Y)
    norm_num at K;omega
  obtain ⟨⟨y,Y,C⟩,Q⟩:=full_big H W (G.mixed_nine M S) (fun u U=>by have:=D _ U;omega)
  have L (r:F) (R:r≠0):Matrix.rays (matrix g 2) i A r≤3:=by
    obtain ⟨v,V,B₁⟩:=Q r R
    have B₂:=cross_two G.color (i:=i) V (S _ V) r
    have B₃:=load_any (d:=3) G.good.free (put_lt i V) R
    rw [load_step G.good.lip] at B₃
    unfold Matrix.rays matrix
    norm_num at B₃;omega
  have E:=L 1 one_ne_zero;have F₁:=L 2 (by decide)
  unfold Matrix.rays matrix at E F₁
  rw [show (2:F)= -1 by decide,←sub_eq_add_neg,sub_neg_eq_add] at F₁
  have V (h:F):groupSize 3 2 (g ∘ put h) A+groupSize 3 2 (g ∘ put h) (A+1)+
      groupSize 3 2 (g ∘ put h) (A-1)=9:=by
    exact (all_orders (groupSize 3 2 (g ∘ put h)) A _ _ (by simp) (by simp)
      ((show ∀A:F,A+1≠A-1 by decide) A)).trans (col_sum _ 2)
  have J:=V (i+1);have K:=V (i-1)
  have X:=D _ Y
  rw [row_sum (i:=i) 2 g A zero_ne_one,full_size S] at X
  norm_num at X;omega

end Torus.Pencil.Arbor.Depth.BranchRay.Peak
