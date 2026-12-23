import TorusFiveArborAtriumRow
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

variable {v₃:F→ℕ}

-- Adapted from TorusFiveArborBranchRayTileSplit for a row with two exterior colors.
theorem tri_separated (G:Pane z f A B i l x) (Y:y<3^3) (W:w<3^3)
    (J:(y:F)≠(w:F)) (M:Matrix.next z i y=Matrix.next z i w)
    (P:BranchRay.Tile.Walk z i l x q y) (T:BranchRay.Tile.Walk z i l x q' w)
    (Q:(q':F)≠0):¬(3:ℤ)^2∣(q':ℤ)-q:=by
  intro L
  have U:=change_slope (j:=0) (s:=2) (by simp) (trim P (by decide:0+2≤4)) L
  have C:=Int.ModEq.sub (trim T (by decide:2≤4)) U
  rw [sub_sub_sub_cancel_right,←mul_sub,sub_sub_sub_cancel_right,dy G.node.good.lip,dx,
    show 2+3=3+1+1 by decide,pow_succ',mul_left_comm ((↑(3:ℕ):ℤ)^3*q') (↑(3:ℕ):ℤ) ((w:ℤ)-y)] at C
  have H:=Int.ModEq.mul_left_cancel' (by decide:(↑(3:ℕ):ℤ)≠0) C
  have K:=H.dvd_iff.mp ((G.color.diff Y W).mp M)
  rw [pow_succ,mul_assoc] at K
  have Z:=(mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)^3≠0)).mp K
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_mul,Int.cast_natCast,Int.cast_sub,
    Int.cast_natCast,Int.cast_natCast] at Z
  exact mul_ne_zero Q (sub_ne_zero.mpr J.symm) Z


-- Adapted from TorusFiveArborBranchRayTileBias for a row with two exterior colors.
theorem tri_bias (G:Pane z f A B i l x) (D:BranchRay.Tile.Rows54 (Matrix.next z i) U₀ V E₀)
    (Y:∀j:F,v₃ j∈BranchRay.Tile.part (Matrix.next z i) j (E₀ j) V):
    ¬(243:ℤ)∣(child z i (v₃ 1)-child z i (v₃ 0))+(child z i (v₃ 2)-child z i (v₃ 0)):=by
  let r:=(A-B)/(i-l)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr G.node.ne) (sub_ne_zero.mpr G.ne.symm)
  have E:A-B=r*(i-l):=(div_mul_cancel₀ _ (sub_ne_zero.mpr G.ne.symm)).symm
  let d:=(U₀-V)/r
  have K (j:F):U₀-V=r*((j+d)-j):=by simp [d,mul_div_cancel₀ _ R]
  choose w W using D.point
  choose p Q T Z using fun j:F=>tri_edge G R E D (K j) (Y j) (W (j+d))
  have F₁ (u v:F) (N:u≠v):¬(3:ℤ)^2∣(p v:ℤ)-p u:=
    tri_separated G (BranchRay.Tile.part_info (Y u)).1 (BranchRay.Tile.part_info (Y v)).1
      (by rw [BranchRay.Tile.part_index (Y u),BranchRay.Tile.part_index (Y v)];exact N)
      ((BranchRay.Tile.part_info (Y u)).2.1.trans (BranchRay.Tile.part_info (Y v)).2.1.symm)
      (T u) (T v) (by rwa [Q])
  have M (j:F):Int.ModEq 243 (child z i (w 0)-child z i (v₃ j))
      (27*((p j:ℤ)*(pivot E₀ (j+d)-pivot E₀ j))):=by
    rw [←mul_assoc]
    apply Int.ModEq.trans _ (Z j)
    rw [Int.modEq_iff_dvd,sub_sub_sub_cancel_right]
    exact G.whole (U₀:=U₀) (fun u=>(D.five u).ge) _ (W 0).lt (W 0).color
      _ (W (j+d)).lt (W (j+d)).color
  have F₂:=sum_mod M
  rw [←mul_sum] at F₂
  have F₃:=F₂.dvd_iff.mpr (mul_dvd_mul_left 27 (pivot_sum E₀ d p Q F₁))
  rw [three_int] at F₃
  intro L
  have U:(81:ℤ)∣child z i (w 0)-child z i (v₃ 0):=by omega
  have C:Matrix.next z i (v₃ 0)=Matrix.next z i (w 0):=
    (G.color.diff (BranchRay.Tile.part_info (Y 0)).1 (W 0).lt).mpr U
  rw [(BranchRay.Tile.part_info (Y 0)).2.1,(W 0).color] at C
  exact D.diff C.symm


-- Adapted from TorusFiveArborBranchRayTileTouch for a row with two exterior colors.
theorem tri_weight (G:Pane z f A B i l x) (Y:BranchRay.Tile.At (Matrix.next z i) h V y)
    (W:BranchRay.Tile.At (Matrix.next z i) o V w) (N:o≠h)
    (D:matchAt 3 4 0 r ((w:ℤ)-y) (child z i w-child z i y)):
    num z i o V≤load 3 4 r (child z i) y:=by
  obtain ⟨j,u,U,rfl⟩:=breakdown Y.lt
  obtain ⟨k,v,P,rfl⟩:=breakdown W.lt
  have K:=Y.index;have M:=W.index
  rw [put_cast] at K M
  subst j
  subst k
  exact Halves.mass_cost N U P W.color (G.agreed o V) le_rfl D G.good.lip

theorem tri_absent (G:Pane z f A B i l x) (R:r≠0)
    (W:∀j:F,BranchRay.Tile.At (Matrix.next z i) j V (v₃ j))
    (L:∀j h:F,h≠j → num z i h V > load 3 4 r (child z i) (v₃ j)):
    (243:ℤ)∣(child z i (v₃ 1)-child z i (v₃ 0))+(child z i (v₃ 2)-child z i (v₃ 0)):=by
  let g:F→F:=fun j=>tint 3 4 (child z i) (v₃ j)
  have D (h o:F):(↑(3:ℕ):ℤ)^4∣child z i (v₃ h)-child z i (v₃ o):=
    (G.color.diff (W o).lt (W h).lt).mp ((W o).color.trans (W h).color.symm)
  have P (h o:F) (N:h≠o):g h-g o≠r*(h-o):=by
    intro E
    apply (L o h N).not_ge
    apply tri_weight G (W o) (W h) N
    apply tint_match (D h o) (by rw [pow_zero,one_mul])
    simpa only [zero_add,Int.cast_sub,Int.cast_natCast,(W h).index,(W o).index] using E
  have K:∀r u v:F,r≠0 → u≠r*(1-0) → v≠r*(2-0) → u-v≠r*(1-2) → u+v=0:=by decide
  have Z:=K r (g 1-g 0) (g 2-g 0) R (P 1 0 (by decide)) (P 2 0 (by decide))
    (by rw [sub_sub_sub_cancel_right];exact P 1 2 (by decide))
  obtain ⟨u,F₁,U⟩:=tint_diff (p:=3) (m:=4) (D 1 0)
  obtain ⟨v,F₂,V₂⟩:=tint_diff (p:=3) (m:=4) (D 2 0)
  have F₃:(3:ℤ)∣u+v:=by
    rw [←show ((3:ℕ):ℤ)=3 by rfl,←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_add,U,V₂]
    exact Z
  rw [F₁,F₂,←mul_add]
  exact mul_dvd_mul_left ((↑(3:ℕ):ℤ)^4) F₃

theorem tri_strike54 (G:Pane z f A B i l x) (D:BranchRay.Tile.Rows54 (Matrix.next z i) U₀ V E₀)
    (K:∀h:F,4≤num z i h V) (R:r≠0):
    ∃v<3^3,Matrix.next z i v=V ∧ 4≤load 3 4 r (child z i) v:=by
  choose v Y using fun j:F=>BranchRay.Tile.chosen (D.single j)
  have H (j:F):BranchRay.Tile.At (Matrix.next z i) j V (v j):=
    ⟨(BranchRay.Tile.part_info (Y j)).1,BranchRay.Tile.part_index (Y j),(BranchRay.Tile.part_info (Y j)).2.1⟩
  by_contra! L
  exact tri_bias G D Y (tri_absent G R H (fun j h _=>lt_of_lt_of_le (L _ (H j).lt (H j).color) (K h)))

end Torus.Pencil.Arbor.Depth.Atrium
