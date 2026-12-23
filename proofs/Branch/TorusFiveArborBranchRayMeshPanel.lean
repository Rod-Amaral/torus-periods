import TorusFiveArborBranchRayMeshLocal
namespace Torus.Pencil.Arbor.Depth.BranchRay.Mesh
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

def amt (z:ℕ→ℤ) (f:ℕ→F) (A i u:F):ℕ:=(bunch z f A i u).card

theorem children (z:ℕ→ℤ) (f:ℕ→F) (A i u:F):
    cells z f A i u=∑j:F,amt (child z i) (f ∘ put i) A j u:=by
  unfold cells field amt bunch
  rw [card_filter]
  rw [show 27=3^(2+1) by decide,sum_digits]
  apply sum_congr rfl
  intro j _
  simp only [card_filter,tint_child,Function.comp_apply,Nat.reduceAdd]
  rfl

theorem panel (z:ℕ→ℤ) (f:ℕ→F) (A i u e:F):
    cells z f A i u=amt (child z i) (f ∘ put i) A e u+
      amt (child z i) (f ∘ put i) A (e+1) u+amt (child z i) (f ∘ put i) A (e-1) u:=by
  rw [children]
  let g:F→ℕ:=fun j=>amt (child z i) (f ∘ put i) A j u
  exact (sum3 g).trans (all_orders g _ _ _ (by simp) (by simp)
    ((show ∀h:F,h+1≠h-1 by decide) e)).symm

theorem amt_size (z:ℕ→ℤ) (S:Solid 3 2 (f ∘ put i) A) (u:F):
    amt z f A i u=groupSize 3 2 (tint 3 3 z ∘ put i) u:=by
  unfold amt bunch groupSize
  congr 1
  apply filter_congr
  intro w W
  exact and_iff_right (S _ (mem_range.mp W))

theorem amt_triple (G:Local z f A B) (S:Solid 3 2 (f ∘ put i) A)
    (N:l≠i) (X:x<3^2) (C:f (put l x)=B) (u:F):
    3∣amt z f A i u:=by
  obtain ⟨a,b,e,D⟩:=classify G S N X C
  rw [amt_size _ S,row_sum (i:=0) 1 _ _ (by decide:(0:F)≠1),D.size,D.size,D.size]
  exact ⟨count a b u,by omega⟩

theorem amt_total (z:ℕ→ℤ) (f:ℕ→F) (A i:F):
    amt z f A i 0+amt z f A i 1+amt z f A i 2=groupSize 3 2 (f ∘ put i) A:=by
  unfold amt bunch groupSize
  rw [card_filter,card_filter,card_filter,card_filter,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro y _
  change _=if f (put i y)=A then (1:ℕ) else 0
  by_cases K:f (put i y)=A
  · rcases Torus.Pencil.Trio.cases3 (tint 3 3 z (put i y)) with J|J|J <;>
      simp only [K,J] <;> decide
  simp [K]
end Torus.Pencil.Arbor.Depth.BranchRay.Mesh
