import TorusFiveArborBranchRayZebraPanel
namespace Torus.Pencil.Arbor.Depth.BranchRay.Zebra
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
open Torus.Pencil.Arbor.Depth.BranchRay.Route


theorem gather (H:Lip 3 z) (T:Tint 3 (m+1) d z g)
    (Q:PartialPrefix 3 m (d+1) (child z i) (g ∘ put i) A)
    (N:0<matrix g m i A) (M:∀j:F,matrix g m j A≤matrix g m i A)
    (R:r≠0) (D:∀x<3^(m+1),g x=A →
      3*load (m+1) (d+1) r z x<groupSize 3 (m+1) g A ∧
      3*load (m+1) (d+1) (-r) z x≤groupSize 3 (m+1) g A):
    PartialPrefix 3 (m+1) (d+2) z g A:=by
  have K:0<(pocket m g A i).card:=by rw [pocket_size];exact N
  obtain ⟨y,Y⟩:=card_pos.mp K
  have W:Panel m g (tint 3 (d+1) z) A r i (tint 3 (d+1) z y):=by
    refine ⟨R,?_,?_,?_,?_⟩
    · rw [pocket_size,row_sum (i:=i) _ _ _ zero_ne_one]
      have :=M (i+1);have :=M (i-1);unfold matrix at *;omega
    · intro j;rw [pocket_size,pocket_size];exact M _
    · intro w E
      obtain ⟨u,U,rfl⟩:=mem_image.mp Y
      obtain ⟨v,V,rfl⟩:=mem_image.mp E
      obtain ⟨U,C⟩:=mem_filter.mp U
      obtain ⟨V,L⟩:=mem_filter.mp V
      have P:(↑(3:ℕ):ℤ)^(d+2)∣z (put i v)-z (put i u):=by
        rw [dy H,pow_succ']
        exact mul_dvd_mul_left _ (Q _ (mem_range.mp U) C _ (mem_range.mp V) L)
      exact z_tint ((pow_dvd_pow _ (by omega:d+1≤d+2)).trans P) P
    intro w W C
    exact ⟨lt_of_le_of_lt (Nat.mul_le_mul_left _ (track_load T W C r)) (D _ W C).1,
      le_trans (Nat.mul_le_mul_left _ (track_load T W C (-r))) (D _ W C).2⟩
  intro u U C w W₁ L
  exact equal_tint ((T.diff U W₁).mp (C.trans L.symm)) ((W.agree W₁ L).trans (W.agree U C).symm)

theorem minimum (G:Basin z g):12≤High (matrix g 2) ∧ High (matrix g 2)≤14:=by
  let M:=matrix g 2
  have V:= (G.profile (mixed G)).1
  have K:∀n∈Peak.chart,n≤1108 ∨ 1203≤n ∧ n≤1405 ∨ 1800≤n:=by decide
  have :=K _ V
  have :=G.limits (mixed G)
  obtain ⟨A,E⟩:=getHigh M
  have L:High M≠18:=by rw [E];exact small G A
  unfold M at L
  have D:High (matrix g 2)≤14:=by omega
  by_contra! P
  have U:High (matrix g 2)≤11:=by omega
  have Q:∀n∈Peak.chart,n=909 ∨ n=1008 ∨ n=1108 ∨ 1203≤n:=by decide
  have :=Q _ V
  obtain ⟨B,W,_⟩:=change G (by omega) (by omega)
  unfold High at U
  rcases Torus.Pencil.Trio.cases3 B with rfl|rfl|rfl <;>omega

end Torus.Pencil.Arbor.Depth.BranchRay.Zebra
