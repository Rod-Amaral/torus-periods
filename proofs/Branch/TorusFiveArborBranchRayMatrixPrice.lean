import TorusFiveArborBranchRayMatrixDeep
namespace Torus.Pencil.Arbor.Depth.BranchRay.Matrix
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

theorem first_bill (H:Lip 3 z) (P:PartialPrefix 3 1 5 z f A) (Q:groupSize 3 1 f A=2):
    ∃w<3^1,f w=A ∧ 1≤need 1 2 5 z w:=by
  have K₀:0<groupSize 3 1 f A:=by omega
  obtain ⟨w,W⟩:=card_pos.mp K₀
  obtain ⟨Y,C⟩:=mem_filter.mp W
  obtain ⟨o,u,U,rfl⟩:=breakdown (mem_range.mp Y)
  have E:=price_step H P (i:=o) U C 2
  have K:groupSize 3 0 (f ∘ put o) A≤1:=
    le_trans (card_filter_le _ _) (card_range _).le
  norm_num only [Nat.reduceAdd] at E
  exact ⟨_,mem_range.mp Y,C,by omega⟩

theorem Clan.second_bill (G:Clan z f A B i l x) (Q:num z i h U₀=6):
    ∃w<3^2,lowerg z i h w=U₀ ∧ 7≤need 2 2 5 (base z i h) w:=by
  have H:=G.good.restrict h
  obtain ⟨w,W,C,P⟩:=first_bill (H.restrict 0).lip (G.fourth Q 0) (G.two Q 0)
  have D:=price_step H.lip (G.six Q) (i:=0) W C 2
  rw [G.two Q] at D
  change groupSize 3 2 (lowerg z i h) U₀=6 at Q
  refine ⟨_,put_lt 0 W,C,?_⟩
  unfold base
  norm_num at D
  omega

theorem Clan.volume (_G:Clan z f A B i l x) (Q:∀h:F,num z i h U₀=6):
    groupSize 3 3 (next z i) U₀=18:=by
  rw [matrix_sum,sumcol]
  change num z i 0 U₀+num z i 1 U₀+num z i 2 U₀=18
  rw [Q,Q,Q]

theorem Clan.third_bill (G:Clan z f A B i l x) (Q:∀h:F,num z i h U₀=6):
    ∃w<3^3,next z i w=U₀ ∧ 33≤need 3 2 5 (child z i) w:=by
  obtain ⟨w,W,C,P⟩:=G.second_bill (Q 0)
  have Z:=G.whole (U₀:=U₀) (fun h=>by rw [Q];decide)
  have D:=price_step G.good.lip Z (i:=0) W C 2
  rw [G.volume Q] at D
  have K:groupSize 3 2 (next z i ∘ put (0:F)) U₀=6:=Q 0
  refine ⟨_,put_lt 0 W,C,?_⟩
  unfold base at P
  norm_num only [Nat.reduceAdd] at D
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Matrix
