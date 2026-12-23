import TorusFiveArborAtriumProfile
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
open Torus.Pencil.Arbor.Depth.BranchRay.Tile
variable {v₂:F→F→ℕ}

-- Adapted from TorusFiveArborBranchRayTilePair for a row with two exterior colors.
theorem tri_tall (G:Pane z f A B i l x) (h:F):
    let g:=Matrix.next z i
    (∀u:F,matrix g 2 h u=5 → Tall g h u) ∧
    (∀u:F,matrix g 2 h u=1 → ∃v:F,v≠u ∧ Tall g h v):=by
  intro g
  obtain ⟨a,b,K⟩:=row_data (G.good.restrict h) (G.color.down G.good.lip h)
  have D:=pair_table (a 0) (a 1) (a 2) (b 0) (b 1) (b 2)
  rw [tri_eta,tri_eta] at D
  dsimp only at D
  have L (j u:F):count (a j) (b j) u=matrix (Matrix.next z i ∘ put h) 1 j u:=
    congrFun (congrFun K.symm j) u
  simp only [←K,L] at D
  have V:matrix g 2 h=sumcol (matrix (g ∘ put h) 1):=funext (matrix_sum _ 1)
  rw [V]
  exact D (G.rows h).2.1


-- Adapted from TorusFiveArborBranchRayTilePath for a row with two exterior colors.
theorem tri_start (G:Pane z f A B i l x) (R:r≠0) (E:A-B=r*(i-l)) (Y:y<3^3):
    ∃q:ℕ,(q:F)=r ∧ BranchRay.Tile.Walk z i l x q y ∧ Bound 3 3 3 q 2 (child z i) y:=by
  obtain ⟨K,L⟩:=aim G.node.tint (I:=i) (L:=l) Y G.ext (G.all _ Y) G.opp E G.ne
  obtain ⟨q,_,U,P⟩:=Sector.extend K L (by decide:0<4)
  exact ⟨q,U,P,anchor_limit G.node.good (put_lt l G.ext) K (by rw [U];exact R) P⟩

theorem tri_agree (G:Pane z f A B i l x) (Y:y<3^3) (W:w<3^3)
    (J:(y:F)=(w:F)) (C:Matrix.next z i y=Matrix.next z i w):
    (3:ℤ)^5∣child z i w-child z i y:=by
  obtain ⟨h,u,U,rfl⟩:=breakdown Y
  obtain ⟨k,v,V,rfl⟩:=breakdown W
  rw [put_cast,put_cast] at J
  subst k
  rw [dy G.good.lip,pow_succ']
  exact mul_dvd_mul_left _ (G.agreed h _ _ U rfl _ V C.symm)

theorem tri_same_slope (G:Pane z f A B i l x)
    (J:(y:F)=(w:F)) (C:(3:ℤ)^5∣child z i w-child z i y)
    (P:BranchRay.Tile.Walk z i l x q y) (T:BranchRay.Tile.Walk z i l x q' w):(3:ℤ)^2∣(q':ℤ)-q:=by
  have K:Exact 3 0 ((put i w:ℤ)-put l x):=by
    refine ⟨by simp,?_⟩
    rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
    simpa only [Int.cast_natCast,put_cast] using G.ne
  apply precise K _ (trim T (by decide:2≤4))
  have Y:z (put i w)-z (put l x)≡z (put i y)-z (put l x) [ZMOD (↑(3:ℕ):ℤ)^(2+3)]:=by
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd,sub_sub_sub_cancel_right,dy G.node.good.lip]
    exact dvd_mul_of_dvd_right C _
  apply (Y.trans (trim P (by decide:2≤4))).trans
  rw [Int.modEq_iff_dvd,←mul_sub,sub_sub_sub_cancel_right,dx,add_comm 2 3,pow_add,mul_assoc]
  apply mul_dvd_mul_left
  apply dvd_mul_of_dvd_right
  rw [pow_succ',pow_one]
  apply mul_dvd_mul_left
  rw [←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast]
  exact J


-- Adapted from TorusFiveArborBranchRayTileSlot for a row with two exterior colors.
theorem tri_locate (G:Pane z f A B i l x) (Y:y<3^3) (W:w<3^3)
    (Q:(q:F)≠0)
    (M:Matrix.next z i w-Matrix.next z i y=(q:F)*(h-y)):
    ∃k:F,BranchRay.Tile.Slot z i q y w h k:=by
  have K:fits 3 1 3 q ((h.val:ℤ)-y) (child z i w-child z i y):=by
    rw [fits,mul_assoc]
    apply (G.color _ Y _ W).trans
    rw [show 1+3=3+1 by decide,pow_succ]
    apply Int.ModEq.mul_left'
    rw [←ZMod.intCast_eq_intCast_iff]
    simpa using M
  obtain ⟨k,P⟩:=liftSlot Q K
  exact ⟨k,by rw [BranchRay.Tile.Slot,add_sub_right_comm];exact P⟩

theorem tri_lands (G:Pane z f A B i l x) (W:w<3^3) (J:(w:F)=h) (C:Matrix.next z i w=g₀)
    (P:BranchRay.Tile.Slot z i q y w h k₀)
    (Z:u∈BranchRay.Tile.part (Matrix.next z i) h k₀ g₀):
    fits 3 2 3 q ((u:ℤ)-y) (child z i u-child z i y):=by
  obtain ⟨D,E,v,V,rfl⟩:=BranchRay.Tile.part_info Z
  have N:=(tri_agree G W D (by rw [J,put_cast]) (C.trans E.symm))
  have L:Int.ModEq 243 (child z i (put h (put k₀ v))-child z i y)
      (child z i w-child z i y):=by
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd,sub_sub_sub_cancel_right]
    exact N
  apply L.trans
  apply Int.ModEq.trans P
  rw [Int.modEq_iff_dvd,←mul_sub,show (put h (put k₀ v):ℤ)-y-(h.val+3^1*(k₀.val:ℤ)-y)=3^2*v by
    simp only [put,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat];ring,
    mul_assoc,mul_left_comm (q:ℤ),←mul_assoc]
  exact dvd_mul_right _ _

end Torus.Pencil.Arbor.Depth.Atrium
