import TorusFiveArborAtriumImages
namespace Torus.Pencil.Arbor.Depth.Atrium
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
open Torus.Pencil.Arbor.Depth.Bower
variable {C₀ C₁ : F}
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
open Torus.Pencil.Arbor.Depth.BranchRay
variable {M:F→F→ℕ} {a₁ a₂ b₁ b₂:F→F}
variable {ρ I₁ L₁ α₁:ZMod p} {φ:ℕ→ZMod p}
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
variable {r' h₀ h₁ h₂ k₀ k₁ k₂ g₀ g₁ g₂ : F}

-- Adapted from TorusFiveArborBranchRayMatrixLimit for a row with two exterior colors.
theorem sum_ray2 (G:Pane z f A B i l x) (R:r≠0) (E:A-B=r*(i-l)) (h u:F):
    num z i h u+BranchRay.Matrix.rays (matrix (BranchRay.Matrix.next z i) 2) h u r=9:=by
  let M:=matrix (BranchRay.Matrix.next z i) 2
  have K:=G.lines R E
  change M h u+BranchRay.Matrix.rays M h u r=9
  change ∀u:F,diagonal M u r=9 at K
  unfold diagonal at K
  unfold BranchRay.Matrix.rays
  have P:∀v w:F,v+w+w=v-w:=by decide
  have Q:∀v w:F,v-w-w=v+w:=by decide
  rcases Torus.Pencil.Trio.cases3 h with rfl|rfl|rfl
  · rw [zero_add,show (0:F)-1=2 by decide,←add_assoc];exact K u
  · rw [sub_self,show (1:F)+1=2 by decide]
    have :=K (u-r)
    rw [sub_add_cancel,Q] at this
    omega
  rw [show (2:F)+1=0 by decide,show (2:F)-1=1 by decide]
  have :=K (u+r)
  rw [P,add_sub_cancel_right] at this
  omega

theorem Pane.budget_sign (G:Pane z f A B i l x) (R:r≠0) (E:A-B=r*(i-l))
    (Y:y<3^2) (C:BranchRay.Matrix.lowerg z i h y=U₀):
    3*load 2 3 r (BranchRay.Matrix.base z i h) y<num z i h U₀ ∧
    (2≤num z i h U₀ → 3*load 2 3 (-r) (BranchRay.Matrix.base z i h) y≤num z i h U₀):=by
  have X:=put_lt h Y
  have D:BranchRay.Matrix.rays (matrix (BranchRay.Matrix.next z i) 2) h U₀ r ≤ cross 2 3 r (child z i) h y:=
    cross_two G.color Y C r
  have T:=sum_ray2 G R E h U₀
  have L:=G.node.tint.count (i:=i) X (G.all _ X) G.ne
    (show B-A=r*(l-i) by linear_combination -E)
  have H:0<groupSize 3 3 (f ∘ put l) B:=card_pos.mpr
    ⟨x,mem_filter.mpr ⟨mem_range.mpr G.ext,G.opp⟩⟩
  have W:mass 3 3 3 z i (put h y) r l≤cross 3 3 r z i (put h y):=
    single_le_sum (f:=mass 3 3 3 z i (put h y) r) (fun _ _=>Nat.zero_le _) (mem_univ l)
  have J:=load_any (d:=3) G.node.good.free (put_lt i X) R
  rw [load_step G.node.good.lip,load_step G.good.lip] at J
  unfold BranchRay.Matrix.base
  constructor
  · norm_num at J;omega
  intro V
  have D₁:BranchRay.Matrix.rays (matrix (BranchRay.Matrix.next z i) 2) h U₀ (-r) ≤ cross 2 3 (-r) (child z i) h y:=
    cross_two G.color Y C (-r)
  have L₁:9≤num z i h U₀+BranchRay.Matrix.rays (matrix (BranchRay.Matrix.next z i) 2) h U₀ (-r):=(G.table R E).1 _ _ V
  have J₁:=load_any (d:=3) G.good.free X (neg_ne_zero.mpr R)
  rw [load_step G.good.lip] at J₁
  norm_num at J₁
  omega


-- Adapted from TorusFiveArborBranchRayMatrixCluster for a row with two exterior colors.
theorem Pane.heavy (G:Pane z f A B i l x) (Q:0<num z i h U₀):
    let M:=matrix (BranchRay.Matrix.lowerg z i h) 1
    ∃j:F,(∀k:F,M k U₀≤M j U₀) ∧ num z i h U₀≤3*M j U₀ ∧
      (M j U₀≤1 ∨ (0<BranchRay.Matrix.rays M j U₀ 1 ∧ 0<BranchRay.Matrix.rays M j U₀ 2)):=by
  intro M
  have H:=G.good.restrict h
  have T:=G.color.down G.good.lip h
  obtain ⟨a,b,K⟩:=row_data H T
  have D:=cell_table (a 0) (a 1) (a 2) (b 0) (b 1) (b 2)
  rw [tri_eta,tri_eta] at D
  dsimp only at D
  have L (j u:F):count (a j) (b j) u=matrix (BranchRay.Matrix.next z i ∘ put h) 1 j u:=
    congrFun (congrFun K.symm j) u
  simp only [←K,L] at D
  have V:num z i h U₀=sumcol M U₀:=matrix_sum _ 1 _
  rw [V] at Q ⊢
  exact D (fun j u I=>⟨rays_bound H T I one_ne_zero,rays_bound H T I (by decide),
    (G.rows h).2.1 j u⟩) U₀ Q


-- Adapted from TorusFiveArborBranchRayMatrixRigid for a row with two exterior colors.
theorem Pane.rigid (G:Pane z f A B i l x)
    (Q:matrix (BranchRay.Matrix.lowerg z i h) 1 e U₀≤1 ∨
      (0<BranchRay.Matrix.rays (matrix (BranchRay.Matrix.lowerg z i h) 1) e U₀ 1 ∧ 0<BranchRay.Matrix.rays (matrix (BranchRay.Matrix.lowerg z i h) 1) e U₀ 2))
    (Y:y∈BranchRay.Matrix.setOf (BranchRay.Matrix.lowerg z i h) U₀ e) (W:w∈BranchRay.Matrix.setOf (BranchRay.Matrix.lowerg z i h) U₀ e):
    tint 3 3 (BranchRay.Matrix.base z i h) w=tint 3 3 (BranchRay.Matrix.base z i h) y:=by
  rcases Q with L|L
  · rw [←size] at L
    rw [card_le_one.mp L w W y Y]
  obtain ⟨v,V,rfl⟩:=mem_image.mp Y
  obtain ⟨u,U,rfl⟩:=mem_image.mp W
  obtain ⟨V,C⟩:=mem_filter.mp V
  obtain ⟨U,J⟩:=mem_filter.mp U
  have H:=G.good.restrict h
  have T:=G.color.down G.good.lip h
  have V₁:v<3^1:=mem_range.mp V
  have U₁:u<3^1:=mem_range.mp U
  have P:=(T.diff (put_lt e V₁) (put_lt e U₁)).mp (C.trans J.symm)
  apply z_tint P
  by_cases K:u=v
  · subst u;rw [sub_self];exact dvd_zero _
  have E:Exact 3 0 ((u:ℤ)-v):=by
    refine ⟨by simp,?_⟩
    rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast]
    intro Z
    have :=congrArg ZMod.val Z
    rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (by simpa using V₁:v<3),
      Nat.mod_eq_of_lt (by simpa using U₁:u<3)] at this
    exact K this.symm
  let Z:=child (BranchRay.Matrix.base z i h) e
  have P₁:(3:ℤ)^(0+2)∣Z u-Z v:=by
    rw [dy H.lip] at P
    change (↑(3:ℕ):ℤ)^(2+1)∣↑(3:ℕ)*(Z u-Z v) at P
    rw [pow_succ'] at P
    exact (mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)≠0)).mp P
  by_contra D
  have Q₁:¬(3:ℤ)^(0+1+2)∣Z u-Z v:=by
    intro N
    apply D
    rw [dy H.lip,pow_succ']
    exact mul_dvd_mul_left _ N
  obtain ⟨ρ,R,F₁⟩:=Pure.sign (d:=2) E P₁ Q₁
  have B₁:=point_cost (by decide:0<1) U₁ E F₁
  have B₂:=load_any (d:=2) H.free (put_lt e V₁) R
  rw [load_step H.lip] at B₂
  have B₃:0<BranchRay.Matrix.rays (matrix (BranchRay.Matrix.lowerg z i h) 1) e U₀ ρ:=by
    rcases (show ∀r:F,r≠0 → r=1 ∨ r=2 by decide) ρ R with rfl|rfl
    · exact L.1
    exact L.2
  have W:0<cross 1 2 ρ (BranchRay.Matrix.base z i h) e v:=lt_of_lt_of_le B₃ (cross_two T V₁ C ρ)
  change 3^0≤load 1 2 ρ (child (child (child z i) h) e) v at B₁
  unfold BranchRay.Matrix.base at W
  norm_num at B₁ B₂
  omega

end Torus.Pencil.Arbor.Depth.Atrium
