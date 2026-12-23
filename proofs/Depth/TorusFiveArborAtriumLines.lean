import TorusFiveArborAtriumMissing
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

-- Adapted from TorusFiveArborBranchRayTileDiag for a row with two exterior colors.
theorem tri_parallel (G:Pane z f A B i l x) (Y:y<3^3) (W:w<3^3)
    (Q:(q:F)=r) (M:Matrix.next z i w-Matrix.next z i y=r*((w:F)-y)):
    fits 3 2 3 q ((put i w:ℤ)-put i y) (z (put i w)-z (put i y)):=by
  have K:=Sector.adjust (j:=0) (by simp) (line_match G.color Y W M) Q
  rw [fits,dx,dy G.node.good.lip,show 2+3=1+3+1 by decide,pow_succ' _ (1+3),
    mul_left_comm ((↑(3:ℕ):ℤ)^3*q) (↑(3:ℕ):ℤ) ((w:ℤ)-y)]
  exact Int.ModEq.mul_left' K

theorem tri_same_diag (G:Pane z f A B i l x) (Y:y<3^3) (W:w<3^3)
    (Q:(q:F)=r) (M:Matrix.next z i w-Matrix.next z i y=r*((w:F)-y))
    (P:BranchRay.Tile.Walk z i l x q y) (T:BranchRay.Tile.Walk z i l x q' w):(3:ℤ)^2∣(q':ℤ)-q:=by
  have K:Exact 3 0 ((put i w:ℤ)-put l x):=by
    refine ⟨by simp,?_⟩
    rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
    simpa only [Int.cast_natCast,put_cast] using G.ne
  apply precise K _ (trim T (by decide:2≤4))
  simpa only [fits,←mul_add,sub_add_sub_cancel] using
    Int.ModEq.add (tri_parallel G Y W Q M) (trim P (by decide:2≤4))

theorem tri_distinct_diag (G:Pane z f A B i l x) (Y:y<3^3) (W:w<3^3)
    (J:(y:F)=(w:F)) (M:Matrix.next z i y≠Matrix.next z i w)
    (P:BranchRay.Tile.Walk z i l x q y) (T:BranchRay.Tile.Walk z i l x q' w):¬(3:ℤ)^2∣(q':ℤ)-q:=by
  intro L
  have U:=change_slope (j:=0) (s:=2) (by simp) (trim P (by decide:0+2≤4)) L
  have C:=Int.ModEq.sub (trim T (by decide:2≤4)) U
  rw [sub_sub_sub_cancel_right,←mul_sub,sub_sub_sub_cancel_right,dy G.node.good.lip,dx] at C
  have D:(↑(3:ℕ):ℤ)^(2+3)∣(↑(3:ℕ):ℤ)^3*q'*(↑(3:ℕ)*((w:ℤ)-y)):=by
    rw [add_comm 2 3,pow_add,mul_assoc]
    apply mul_dvd_mul_left
    apply dvd_mul_of_dvd_right
    rw [pow_succ',pow_one]
    apply mul_dvd_mul_left
    rw [←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast]
    exact J
  have H:=C.dvd_iff.mpr D
  rw [show 2+3=3+1+1 by decide,pow_succ'] at H
  exact M ((G.color.diff Y W).mpr ((mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)≠0)).mp H))


-- Adapted from TorusFiveArborBranchRayTileRep for a row with two exterior colors.
theorem tri_source (G:Pane z f A B i l x) (Y:y∈BranchRay.Tile.part (Matrix.next z i) h (E₀ h) g₀)
    (W:BranchRay.Tile.At (Matrix.next z i) h g₀ w) (q:ℕ):
    BranchRay.Tile.Slot z i q y w h (E₀ h):=by
  apply Int.ModEq.trans _ (self_slot Y z i q)
  rw [Int.modEq_iff_dvd,sub_sub_sub_cancel_right]
  exact tri_agree G W.lt (BranchRay.Tile.part_info Y).1 (W.index.trans (BranchRay.Tile.part_index Y).symm)
    (W.color.trans (BranchRay.Tile.part_info Y).2.1.symm)

theorem tri_one_along (G:Pane z f A B i l x) (R:r≠0) (E:A-B=r*(i-l))
    (D:BranchRay.Tile.Rows (Matrix.next z i) a₁ a₂ E₀)
    (J:Function.Injective (fun j:F=>a₂ j-r*j))
    (L:α+r*h₀=a₁ h₀) {v₂:F→ℕ}
    (W:∀j:F,BranchRay.Tile.At (Matrix.next z i) j (α+r*j) (v₂ j))
    (T:BranchRay.Tile.Walk z i l x q (v₂ 0)) (h:F):
    BranchRay.Tile.Along z i q E₀ h₀ h (v₂ h₀) (v₂ h):=by
  by_cases N:h=h₀
  · subst h;simp [BranchRay.Tile.Along,fits]
  have K:0<(BranchRay.Tile.part (Matrix.next z i) h (E₀ h) (α+r*h)).card:=by
    rw [part_count,D.shape,shape441,ite_eq_right (tri_sparse G R E D L N)]
    split <;> simp
  obtain ⟨y,Y⟩:=card_pos.mp K
  obtain ⟨H,C,_⟩:=BranchRay.Tile.part_info Y
  obtain ⟨q',Q,P,T'⟩:=tri_start G R E H
  have V:=tri_source G Y (W h) q'
  have I:(q':F)≠0:=by rwa [Q]
  have F₁:Matrix.next z i y=α+(q':F)*y:=by rw [BranchRay.Tile.part_index Y,Q,C]
  have F₂ (j:F):BranchRay.Tile.At (Matrix.next z i) j (α+(q':F)*j) (v₂ j):=by rw [Q];exact W j
  obtain ⟨k,K₁,K₂,F₃⟩:=tri_total_at G H I T' F₁ F₂ V
  rw [Q] at F₃
  have O:=K₂ h₀
  rw [tri_hole G R E D J L N K₁ F₃] at O
  have M:=Int.ModEq.sub O V
  rw [sub_sub_sub_cancel_right,←mul_sub,sub_sub_sub_cancel_right] at M
  have S:=tri_same_diag G H (W 0).lt Q (by rw [(W 0).color,C,BranchRay.Tile.part_index Y,(W 0).index];ring) P T
  exact change_slope (j:=0) (s:=2) (by simp) M S


-- Adapted from TorusFiveArborBranchRayTileMoment for a row with two exterior colors.
theorem tri_connect (G:Pane z f A B i l x) (R:r≠0) (E:A-B=r*(i-l))
    (D:BranchRay.Tile.Rows (Matrix.next z i) a₁ a₂ E₀)
    (J:Function.Injective (fun j:F=>a₂ j-r*j))
    (W:∀j u:F,BranchRay.Tile.At (Matrix.next z i) j u (v₂ j u))
    (T:BranchRay.Tile.Walk z i l x q (v₂ 0 α)) (h:F):
    BranchRay.Tile.Along z i q E₀ h 0 (v₂ h (α+r*h)) (v₂ 0 α):=by
  obtain ⟨j,L⟩:=tri_onto G R E D α
  have U:BranchRay.Tile.Walk z i l x q (v₂ 0 (α+r*0)):=by simpa using T
  have P:=tri_one_along G R E D J L (v₂:=fun j=>v₂ j (α+r*j)) (fun k=>W _ _) U
  have K:=Int.ModEq.sub (P 0) (P h)
  rw [sub_sub_sub_cancel_left,←mul_sub,sub_sub_sub_cancel_left,mul_zero,add_zero] at K
  exact K

end Torus.Pencil.Arbor.Depth.Atrium
