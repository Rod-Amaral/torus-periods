import TorusFiveArborBranchRayMeshPanel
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

theorem unusual (G:Clan z f A B i l x) (G':Clan z f A B h l x) (N:h≠i):
    ∃e:F,groupSize 3 2 ((f ∘ put l) ∘ put e) A=6 ∧
      ∀u:F,amt (child z l) (f ∘ put l) A e u=2:=by
  obtain ⟨e,u,U,R⟩:=breakdown (show x<3^3 from G.ext)
  have S (o:F) (L:o≠e):Solid 3 2 ((f ∘ put l) ∘ put o) A:=
    excluded G (by rw [R,put_cast];exact L)
  obtain ⟨v,V⟩:=required G G' N
  have K:groupSize 3 3 (f ∘ put l) A=24:=by
    rw [←cells_total z,V,V,V]
    exact (show ∀v:F,(if (0:F)=v then (2:ℕ) else 11)+(if (1:F)=v then 2 else 11)+
      (if (2:F)=v then 2 else 11)=24 by decide) v
  rw [row_sum (i:=e) 2 _ _ (by decide:(0:F)≠1),
    full_size (S (e+1) (by simp)),full_size (S (e-1) (by simp))] at K
  norm_num at K
  have D (w:F):2≤amt (child z l) (f ∘ put l) A e w:=by
    have H:=panel z f A l w e
    rw [V] at H
    have T (o:F) (L:o≠e):3∣amt (child z l) (f ∘ put l) A o w:=
      amt_triple (weak_node G.node l) (S o L) L.symm U (by rw [←R];exact G.opp) w
    have :=T (e+1) (by simp);have :=T (e-1) (by simp)
    split at H <;> omega
  refine ⟨e,by omega,?_⟩
  intro w
  have :=amt_total (child z l) (f ∘ put l) A e
  have :=D 0;have :=D 1;have :=D 2
  rcases Torus.Pencil.Trio.cases3 w with rfl|rfl|rfl <;> omega
end Torus.Pencil.Arbor.Depth.BranchRay.Mesh
