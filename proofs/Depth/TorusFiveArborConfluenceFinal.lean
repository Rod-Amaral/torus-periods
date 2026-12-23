import TorusFiveArborConfluenceRotation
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

structure Even (z:ℕ→ℤ) (g:ℕ→F):Prop where
  bank:Bank z g
  same:∀i u:F,matrix g 3 i u=matrix g 3 0 u
  top:Zebra.top (matrix g 3 0)=12

theorem Even.maximum (G:Even z g) (i:F):Zebra.top (matrix g 3 i)=12:=by
  rw [funext (G.same i)]
  exact G.top

theorem Even.min (G:Even z g) (i:F):Zebra.lo (matrix g 3 i)=3:=by
  have B:=G.bank.basin i
  have V:High (matrix (g ∘ put i) 2)=12:=by simp only [High,Zebra.col];exact G.maximum i
  have L:=small B V.le
  have T:=(B.profile (Summit.mixed B)).1
  rw [V] at T
  have C:∀k∈Peak.chart,k<1200 ∨ k=1203 ∨ 1204≤k:=by decide
  have :=C _ T
  have Q:Low (matrix (g ∘ put i) 2)=3:=by omega
  simp only [Low,Zebra.col] at Q
  exact Q

theorem Even.positions (G:Even z g):∃A B C:F,A≠B ∧ A≠C ∧ B≠C ∧
    ∀i:F,matrix g 3 i A=12 ∧ matrix g 3 i B=12 ∧ matrix g 3 i C=3:=by
  have V:=G.maximum 0
  have L:=G.min 0
  have K:matrix g 3 0 0+matrix g 3 0 1+matrix g 3 0 2=27:=col_sum _ _
  unfold Zebra.top at V
  unfold Zebra.lo at L
  by_cases W:matrix g 3 0 0=3
  · refine ⟨1,2,0,by decide,by decide,by decide,fun i=>?_⟩
    rw [G.same i 0,G.same i 1,G.same i 2];omega
  by_cases J:matrix g 3 0 1=3
  · refine ⟨0,2,1,by decide,by decide,by decide,fun i=>?_⟩
    rw [G.same i 0,G.same i 1,G.same i 2];omega
  refine ⟨0,1,2,by decide,by decide,by decide,fun i=>?_⟩
  rw [G.same i 0,G.same i 1,G.same i 2];omega

theorem Even.rays (G:Even z g) (i u:F) (R:r≠0):
    matrix g 3 i u+Matrix.rays (matrix g 3) i u r=27:=by
  have E:=three_labels (g ∘ put i) 3 u R
  change matrix g 3 i u+matrix g 3 i (u+r)+matrix g 3 i (u-r)=27 at E
  rw [Matrix.rays,G.same (i+1),G.same (i-1),←G.same i,←G.same i,←add_assoc]
  exact E

theorem Even.light (G:Even z g) (D:matrix g 3 i A=12) (R:r≠0)
    (X:x<3^3) (C:g (put i x)=A):load 3 4 r (child z i) x≤4:=by
  have E:=G.rays i A R
  have Q:=Peak.limit G.bank.good G.bank.color R (i:=i) X C
  norm_num only [Nat.reducePow] at Q
  omega

theorem Even.tight (G:Even z g) (D:matrix g 3 i A=12):
    Tight (child z i) (g ∘ put i) A:=by
  refine ⟨G.bank.basin i,D,fun _ R _ X C=>G.light D R X C,?_⟩
  intro x X C
  have W:=G.bank.spent X (i:=i) (A:=A) C
  rw [matrix_sum g 3] at W
  have T:sumcol (matrix g 3) A=36:=by
    rw [G.same i] at D
    unfold sumcol
    rw [G.same 1,G.same 2,D]
  have K (r:F) (R:r≠0):24≤Flow.toll 3 4 z (put i x) 4 r:=by
    obtain ⟨_,_,u,_,_,_,K⟩:=G.positions
    have M:matrix g 3 i u=3:=(K i).2.2
    have V:=G.rays i u R
    exact le_trans (by omega:24≤Matrix.rays (matrix g 3) i u r)
      (G.bank.toll (put_lt i X) (by omega:0<matrix g 3 i u) r)
  have :=K 1 one_ne_zero
  have :=K 2 (by decide)
  omega


theorem exclude_bank (G:Bank z g) (K:Tight (child z i) (g ∘ put i) A)
    (J:Tight (child z l) (g ∘ put l) B) (X:x<3^3)
    (I:i≠l) (D:B-g (put i x)=r*(l-i)) (R:r≠0)
    (W:∀y∈Zebra.pocket 2 (g ∘ put i) A h,
      Exact 3 0 ((y:ℤ)-x) ∧ matchAt 3 4 0 r ((y:ℤ)-x) (child z i y-child z i x)):False:=by
  let V:=Zebra.pocket 2 (g ∘ put i) A h
  let a (q:ℕ):=countIn (child z i) x q V
  let b (q:ℕ):=countOut z (put i x) q l (g ∘ put l) B
  have P (q:ℕ) (Q:q∈Sheaf.rays 2 r):a q+b q≤2:=by
    have N:(q:F)≠0:=(mem_filter.mp Q).2.trans_ne R
    have L:=quota G.good (put_lt i X) N
    rw [Tree.sum_digits 3 3] at L
    let m (j:F):=∑y∈range (3^3),price z (put i x) q (put j y)
    obtain ⟨j,U,Z⟩:=Torus.Pencil.Trio.other I
    have F₁:=Braid.row m I Z.symm U.symm
    change ∑j:F,m j≤9 at L
    rw [F₁] at L
    have C:3*a q≤m i:=in_charge G.good V (fun _ Y=>mem_range.mpr (Zebra.pocket_info Y).1)
      (fun _ Y=>(W _ Y).1) q i
    have E:4*b q≤m l:=out_charge J I q
    have T:a q≤2:=K.sparse N x h
    omega
  have E:4≤∑q∈Sheaf.rays 2 r,a q:=by
    have Q:=in_total V W
    rw [show V.card=4 from K.pocket_count h] at Q
    exact Q
  have F₁:3≤∑q∈Sheaf.rays 2 r,b q:=out_total G.good G.color J X I D
  have M:=sum_le_sum P
  rw [sum_add_distrib,sum_const,smul_eq_mul,Sheaf.number (by decide:0<2)] at M
  omega

theorem Even.false (G:Even z g):False:=by
  obtain ⟨A,B,C,N,_,_,U⟩:=G.positions
  let i:F:=0
  have K:=G.tight (U i).1
  obtain ⟨h,r,x,X,D,_,R,W⟩:=K.move
  let l:=i+(B-A)/r
  have V:i≠l:=by simp [l,R,sub_ne_zero.mpr N.symm]
  have E:B-g (put i x)=r*(l-i):=by
    change g (put i x)=A at D
    rw [D,show l-i=(B-A)/r by unfold l;ring,mul_div_cancel₀ _ R]
  apply exclude_bank G.bank K (G.tight (U l).2.1) X V E R (h:=h)
  intro y Y
  obtain ⟨u,Q,rfl⟩:=mem_image.mp Y
  obtain ⟨Q,O⟩:=mem_filter.mp Q
  exact W _ (mem_range.mp Q) O

end Torus.Pencil.Arbor.Depth.Confluence
