import TorusFiveArborSurveyTable
namespace Torus.Pencil.Arbor.Depth.Survey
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

theorem absence (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (S:Solid 3 5 (f ∘ put i) A) (I:i≠l) (N:B≠A):
    ∃k<9,∀y<243,y≡k [MOD 9] → f (put l y)≠B:=by
  have K:=miss27 H T S I N
  have Q:=Reciprocal.counts 5 2 l f B
  norm_num only [Nat.reducePow,Nat.reduceAdd] at Q
  obtain ⟨k,M⟩:=card_pos.mp (by omega:0<(emptyClasses 5 2 l f B).card)
  obtain ⟨U,V⟩:=mem_filter.mp M
  exact ⟨_,mem_range.mp U,V⟩

theorem floor (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (S:Solid 3 5 (f ∘ put i) A) (I:i≠l) (N:B≠A)
    (V:∀w<3^5,f (put l w)=A ∨ f (put l w)=B):
    27≤groupSize 3 5 (f ∘ put l) A:=by
  obtain ⟨k,K,Q⟩:=absence H T S I N
  let W:=(range (3^5)).filter (fun y:ℕ=>(3:ℤ)^2∣(y:ℤ)-k)
  have E:W.card=27:=Tree.residue_size (by decide:2≤5) k
  rw [←E]
  apply card_le_card
  intro y Y
  obtain ⟨D,M⟩:=mem_filter.mp Y
  refine mem_filter.mpr ⟨D,(V _ (mem_range.mp D)).resolve_right (Q _ (mem_range.mp D) ?_)⟩
  apply Nat.ModEq.symm
  rw [Nat.modEq_iff_dvd]
  norm_num at M ⊢
  exact M

theorem popular297 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (S:Solid 3 5 (f ∘ put i) A) (N:B≠A) (V:Binary 6 f A B):
    297≤groupSize 3 6 f A:=by
  obtain ⟨l,h,M,N₁,K⟩:=Rift.others i
  have W:=floor H T S M N (fun _ X=>V _ (put_lt l X))
  have D:=floor H T S N₁ N (fun _ X=>V _ (put_lt h X))
  have U:=Braid.row (fun j=>groupSize 3 5 (f ∘ put j) A) M N₁ K
  rw [Duet.sizes (m:=5),U,full_size S]
  omega

theorem binary729 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (V:Binary 6 f A B) (N:A≠B):
    ∃i u:F,Solid 3 5 (f ∘ put i) u ∧ 297≤groupSize 3 6 f u:=by
  obtain ⟨x,X,Q⟩:=Zebra.full729 H T V N
  have S:Solid 3 5 (f ∘ put (x:F)) (f x):=by
    intro w W
    apply Q _ (put_lt _ W)
    exact same_row 5 (x:F) _ (row_mem.mpr ⟨X,rfl⟩) _ (row_mem.mpr ⟨put_lt _ W,put_cast _ _⟩)
  refine ⟨_,_,S,?_⟩
  rcases V x X with M|M
  · rw [M] at S ⊢
    exact popular297 H T S N.symm V
  rw [M] at S ⊢
  exact popular297 H T S N (fun _ X=>(V _ X).symm)

end Torus.Pencil.Arbor.Depth.Survey
