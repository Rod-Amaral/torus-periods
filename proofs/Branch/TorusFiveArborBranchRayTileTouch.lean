import TorusFiveArborBranchRayTileBias
namespace Torus.Pencil.Arbor.Depth.BranchRay.Tile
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

variable {v₂:F→ℕ}

theorem weight (G:Clan z f A B i l x) (Y:At (Matrix.next z i) h V y)
    (W:At (Matrix.next z i) o V w) (N:o≠h)
    (D:matchAt 3 4 0 r ((w:ℤ)-y) (child z i w-child z i y)):
    num z i o V≤load 3 4 r (child z i) y:=by
  obtain ⟨j,u,U,rfl⟩:=breakdown Y.lt
  obtain ⟨k,v,P,rfl⟩:=breakdown W.lt
  have K:=Y.index;have M:=W.index
  rw [put_cast] at K M
  subst j
  subst k
  exact Halves.mass_cost N U P W.color (G.agreed o V) le_rfl D G.good.lip

theorem absent (G:Clan z f A B i l x) (R:r≠0)
    (W:∀j:F,At (Matrix.next z i) j V (v₂ j))
    (L:∀j h:F,h≠j → num z i h V > load 3 4 r (child z i) (v₂ j)):
    (243:ℤ)∣(child z i (v₂ 1)-child z i (v₂ 0))+(child z i (v₂ 2)-child z i (v₂ 0)):=by
  let g:F→F:=fun j=>tint 3 4 (child z i) (v₂ j)
  have D (h o:F):(↑(3:ℕ):ℤ)^4∣child z i (v₂ h)-child z i (v₂ o):=
    (G.color.diff (W o).lt (W h).lt).mp ((W o).color.trans (W h).color.symm)
  have P (h o:F) (N:h≠o):g h-g o≠r*(h-o):=by
    intro E
    apply (L o h N).not_ge
    apply weight G (W o) (W h) N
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

theorem strike54 (G:Clan z f A B i l x) (D:Rows54 (Matrix.next z i) U₀ V E₀)
    (K:∀h:F,4≤num z i h V) (R:r≠0):
    ∃v<3^3,Matrix.next z i v=V ∧ 4≤load 3 4 r (child z i) v:=by
  choose v Y using fun j:F=>chosen (D.single j)
  have H (j:F):At (Matrix.next z i) j V (v j):=
    ⟨(part_info (Y j)).1,part_index (Y j),(part_info (Y j)).2.1⟩
  by_contra! L
  exact bias G D Y (absent G R H (fun j h _=>lt_of_lt_of_le (L _ (H j).lt (H j).color) (K h)))
end Torus.Pencil.Arbor.Depth.BranchRay.Tile
