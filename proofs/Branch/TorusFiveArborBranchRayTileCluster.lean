import TorusFiveArborBranchRayTileEdge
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

theorem confined (G:Clan z f A B i l x) (Y:y<3^3) (C:f (put l y)=B):(y:F)=x:=by
  let r:=(A-B)/(i-l)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr G.node.ne) (sub_ne_zero.mpr G.ne.symm)
  have E:A-B=r*(i-l):=(div_mul_cancel₀ _ (sub_ne_zero.mpr G.ne.symm)).symm
  rcases three_cases G R E with ⟨H,_⟩|⟨H,_⟩|⟨H,_⟩
  · exact tight54 G H Y C
  · exact tight441 G H Y C
  exact tight441 G H Y C

theorem excluded (G:Clan z f A B i l x) (N:h≠(x:F)):
    Solid 3 2 ((f ∘ put l) ∘ put h) A:=by
  intro u U
  apply (G.node.binary _ (put_lt l (put_lt h U))).resolve_right
  intro W
  exact N ((put_cast h u).symm.trans (confined G (put_lt h U) W))

theorem two_nines (G:Clan z f A B i l x) (h:F):
    ∃o:F,∀j:F,j≠o → Solid 3 2 ((f ∘ put h) ∘ put j) A:=by
  by_cases N:h=i
  · subst h
    exact ⟨0,fun j _ _ U=>G.all _ (put_lt j U)⟩
  by_cases P:∃u<3^3,f (put h u)=B
  · obtain ⟨u,U,C⟩:=P
    have H:Clan z f A B i h u:=⟨G.node,G.all,N,U,C,G.budget⟩
    exact ⟨u,fun _ J=>excluded H J⟩
  push Not at P
  exact ⟨0,fun j _ u U=>(G.node.binary _ (put_lt h (put_lt j U))).resolve_right
    (P _ (put_lt j U))⟩

theorem minimum (G:Clan z f A B i l x) (h:F):
    18≤groupSize 3 3 (f ∘ put h) A:=by
  obtain ⟨o,O⟩:=two_nines G h
  rw [row_sum (i:=o) 2 _ _ (by decide:(0:F)≠1),
    full_size (O (o+1) (by simp)),full_size (O (o-1) (by simp))]
  norm_num

theorem local63 (G:Clan z f A B i l x):63≤groupSize 3 4 f A:=by
  rw [row_sum (i:=i) 3 _ _ (by decide:(0:F)≠1),full_size G.all]
  have :=minimum G (i+1)
  have :=minimum G (i-1)
  norm_num
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Tile
