import TorusFiveArborBranchRayMeshLine
namespace Torus.Pencil.Arbor.Depth.BranchRay.Mesh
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

def kind (u v:F) (s:Bool) (j:F):ℕ:=
  if s then 9 else if u=v then (if j=u then 3 else 12)
  else if j=u then 15 else if j=v then 12 else 0

def ceiling (a b:F→ℕ) (u:F):ℕ:=
  27-max (a (u+1)+b (u-1)) (a (u-1)+b (u+1))

theorem bound (G:Node 3 z f A B) (N:h≠i) (L:o≠i) (J:h≠o):
    ∀u:F,cells z f A i u≤ceiling (cells z f A h) (cells z f A o) u:=by
  intro u
  have K:u+1≠u-1:=(show ∀u:F,u+1≠u-1 by decide) u
  have V:=line G (U₀:=u+1) (W:=u-1) (V:=u) N L J (by simp) (by simp) K
  have V₁:=line G (U₀:=u-1) (W:=u+1) (V:=u) N L J (by simp) (by simp) K.symm
  unfold ceiling
  omega

theorem kinds (G:Clan z f A B i l x):
    ∃u v:F,∃s:Bool,cells z f A i=kind u v s:=by
  let r:=(A-B)/(i-l)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr G.node.ne) (sub_ne_zero.mpr G.ne.symm)
  have E:A-B=r*(i-l):=(div_mul_cancel₀ _ (sub_ne_zero.mpr G.ne.symm)).symm
  have H (j:F):cells z f A i j=sumcol (matrix (Matrix.next z i) 2) j:=by
    rw [cells_eq _ G.all]
    exact matrix_sum _ 2 _
  rcases three_cases G R E with ⟨⟨u,v,N,M⟩,_⟩|⟨⟨u,M⟩,_⟩|⟨⟨u,M⟩,_⟩
  · refine ⟨u,v,false,?_⟩
    funext j
    rw [H,sumcol,M,M,M]
    simp only [kind,Bool.false_eq_true,ite_false,ite_eq_right N]
    split_ifs <;> decide
  · refine ⟨u,u,false,?_⟩
    funext j
    rw [H,sumcol,M,M,M]
    simp [kind]
    split <;> decide
  refine ⟨0,0,true,?_⟩
  funext j
  rw [H,sumcol,M,M,M]
  exact (show ∀j r u:F,r≠0 →
    (if j=u-r*0 then (1:ℕ) else 4)+(if j=u-r*1 then 1 else 4)+
    (if j=u-r*2 then 1 else 4)=9 by decide) j r u R

theorem large_cells (G:Clan z f A B i l x) (Y:uniform54 (matrix (Matrix.next z i) 2)):
    ∃u v e,Rows54 (Matrix.next z i) u v e ∧ (∀j:F,4≤num z i j v) ∧ cells z f A i=kind u v false:=by
  obtain ⟨a,b,N,M⟩:=Y
  obtain ⟨u,v,e,D⟩:=build54 G ⟨a,b,N,M⟩
  have P:=D.five 0
  rw [M] at P
  have K:u=a:=by split at P <;> first | assumption | (split at P <;> omega)
  subst a
  have L:0<matrix (Matrix.next z i) 2 0 v:=by
    unfold matrix
    rw [row_sum (i:=e 0) 1 _ _ (by decide:(0:F)≠1)]
    have I:=D.single 0
    unfold matrix at I
    omega
  rw [M,ite_eq_right D.diff.symm] at L
  have J:v=b:=by split at L <;> first | assumption | omega
  subst b
  refine ⟨u,v,e,D,fun j=>?_,?_⟩
  · rw [num,M,ite_eq_right D.diff.symm,ite_eq_left rfl]
  funext j
  rw [cells_eq _ G.all,matrix_sum _ 2,sumcol,M,M,M]
  simp only [kind,Bool.false_eq_true,ite_false,ite_eq_right N]
  split_ifs <;> decide
end Torus.Pencil.Arbor.Depth.BranchRay.Mesh
