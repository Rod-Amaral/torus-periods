import TorusFiveArborBranchRayTileTouch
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

theorem min78 (G:Clan z f A B i l x) (R:r≠0) (E:A-B=r*(i-l))
    (M:cyclic441 (matrix (Matrix.next z i) 2) r')
    (L:lower (matrix (Matrix.next z i) 2) r 8):
    78≤groupSize 3 4 f A:=by
  let s:=l-i
  have K:s≠0:=sub_ne_zero.mpr G.ne
  have J:i+s=l:=by simp [s]
  have H:=only_one G M (h:=i-s) (by simp [K]) (by
    intro W
    exact (show ∀i s:F,s≠0 → i+s≠i-s by decide) i s K (J.trans W.symm))
  rw [row_sum (i:=i) 3 _ _ K.symm,J,full_size G.all,full_size H]
  have Y:=G.neighbor R G.ne (show B-A=r*(l-i) by linear_combination -E) L
  norm_num
  omega

theorem consequence (G:Clan z f A B i l x):
    (∀j:F,∃o:F,∀h:F,h≠o → Solid 3 2 ((f ∘ put j) ∘ put h) A) ∧
    63≤groupSize 3 4 f A ∧
    (uniform54 (matrix (Matrix.next z i) 2) ∨ 78≤groupSize 3 4 f A):=by
  refine ⟨two_nines G,local63 G,?_⟩
  let r:=(A-B)/(i-l)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr G.node.ne) (sub_ne_zero.mpr G.ne.symm)
  have E:A-B=r*(i-l):=(div_mul_cancel₀ _ (sub_ne_zero.mpr G.ne.symm)).symm
  rcases three_cases G R E with ⟨H,_⟩|⟨H,L,_⟩|⟨H,L,_⟩
  · exact Or.inl H
  · exact Or.inr (min78 G R E H L)
  exact Or.inr (min78 G R E H L)
end Torus.Pencil.Arbor.Depth.BranchRay.Tile
