import TorusFiveArborScreenSeats
namespace Torus.Pencil.Arbor.Depth.Screen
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

theorem exclude (G:Panel z g) (K:Tight (child z i) (g ∘ put i) A)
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

theorem Panel.false (G:Panel z g):False:=by
  obtain ⟨A,B,C,N,_,_,U⟩:=G.positions
  let i:F:=0
  have K:=G.tight (U i).1
  obtain ⟨h,r,x,X,D,_,R,W⟩:=K.move
  let l:=i+(B-A)/r
  have V:i≠l:=by simp [l,R,sub_ne_zero.mpr N.symm]
  have E:B-g (put i x)=r*(l-i):=by
    change g (put i x)=A at D
    rw [D,show l-i=(B-A)/r by unfold l;ring,mul_div_cancel₀ _ R]
  apply exclude G K (G.tight (U l).2.1) X V E R (h:=h)
  intro y Y
  obtain ⟨u,Q,rfl⟩:=mem_image.mp Y
  obtain ⟨Q,O⟩:=mem_filter.mp Q
  exact W _ (mem_range.mp Q) O

end Torus.Pencil.Arbor.Depth.Screen
