import TorusFiveArborBranchRayTileFive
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

theorem edge (G:Clan z f A B i l x) (R:r≠0) (E:A-B=r*(i-l))
    (D:Rows54 (Matrix.next z i) U₀ V E₀) (L:U₀-V=r*(h₁-h₀))
    (Y:y∈part (Matrix.next z i) h₀ (E₀ h₀) V) (W:At (Matrix.next z i) h₁ U₀ w):
    ∃q:ℕ,(q:F)=r ∧ Walk z i l x q y ∧ Along z i q E₀ h₁ h₀ w y:=by
  obtain ⟨q,Q,T,C⟩:=start G R E (part_info Y).1
  refine ⟨q,Q,T,?_⟩
  have N:h₀≠h₁:=by
    intro N
    rw [N,sub_self,mul_zero] at L
    exact D.diff (sub_eq_zero.mp L)
  obtain ⟨k,K⟩:=locate G (part_info Y).1 W.lt (by rw [Q];exact R:(q:F)≠0) (h:=h₁)
    (by rw [Q,part_index Y,(part_info Y).2.1,W.color,L])
  have B₁:=small G N C Y W.lt W.index W.color K
  unfold lowerg at B₁
  rw [D.single] at B₁
  have S:k=E₀ h₁:=by by_contra Z;rw [D.pairs _ _ Z] at B₁;omega
  rw [S] at K
  have J:=Int.ModEq.sub K (self_slot Y z i q)
  rw [sub_sub_sub_cancel_right,←mul_sub,sub_sub_sub_cancel_right] at J
  exact J

theorem tight54 (G:Clan z f A B i l x) (P:uniform54 (matrix (Matrix.next z i) 2))
    (Y:y<3^3) (C:f (put l y)=B):(y:F)=x:=by
  let r:=(A-B)/(i-l)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr G.node.ne) (sub_ne_zero.mpr G.ne.symm)
  have E:A-B=r*(i-l):=(div_mul_cancel₀ _ (sub_ne_zero.mpr G.ne.symm)).symm
  have G':Clan z f A B i l y:=⟨G.node,G.all,G.ne,Y,C,G.budget⟩
  obtain ⟨a,b,e,D⟩:=build54 G P
  let h:=(a-b)/r
  have H:h≠0:=div_ne_zero (sub_ne_zero.mpr D.diff) R
  have L:a-b=r*(h-0):=by simp [h,mul_div_cancel₀ _ R]
  obtain ⟨v,V⟩:=chosen (D.single 0)
  obtain ⟨w,W⟩:=D.point h
  obtain ⟨q,Q,T,O⟩:=edge G R E D L V W
  obtain ⟨q',_,T',O'⟩:=edge G' R E D L V W
  exact squeeze G Y R E Q T T' (pivot_diff e H) O O'
end Torus.Pencil.Arbor.Depth.BranchRay.Tile
