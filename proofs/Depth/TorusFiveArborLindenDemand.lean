import TorusFiveArborLindenTransfer
namespace Torus.Pencil.Arbor.Depth.Linden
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
open Torus.Pencil.Arbor.Depth.Fibre
open Torus.Pencil.Arbor.Depth.Wave
open Torus.Pencil.Arbor.Depth.Orchard
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Shoal
open Torus.Pencil.Arbor.Depth.Pillar
variable {C₀ C₁ : F}
open Torus.Pencil.Arbor.Depth.Cypress

theorem Wing.many (G:Wing z f) (V:Solid 3 4 (f ∘ put i) A):
    ∀j:F,54≤groupSize 3 4 (f ∘ put j) A:=by
  obtain ⟨B,J⟩:=G.heavy (i+1)
  obtain ⟨C,K⟩:=G.heavy (i-1)
  have E:B=A:=by
    by_contra N
    have H:=G.cap V (sub_ne_zero.mpr N)
    unfold Matrix.rays at H
    rw [add_sub_cancel] at H
    omega
  have D:C=A:=by
    by_contra N
    have H:=G.cap V (sub_ne_zero.mpr (Ne.symm N))
    unfold Matrix.rays at H
    rw [sub_sub_cancel] at H
    omega
  subst B C
  intro j
  rcases (show ∀i j:F,j=i ∨ j=i+1 ∨ j=i-1 by decide) i j with rfl|rfl|rfl
  · rw [full_size V];decide
  · exact J
  exact K

theorem Wing.demand (G:Wing z f) (V:Solid 3 4 (f ∘ put i) A) (R:r≠0):
    ∃x<3^5,f x=A ∧ 27≤load 5 3 r z x:=by
  by_contra! L
  have P:PartialPrefix 3 5 3 z f A:=by
    intro x X C y Y D
    exact (G.tint.diff X Y).mp (C.trans D.symm)
  have W:=transfer G.good.lip P (G.many V) (ρ:=r)
    (fun x X C=>by change 2*load 5 3 r z x<54;have:=L _ X C;omega) i
  have J:Prefix 3 4 3 (child z i):=fun x X y Y=>W x X (V x X) y Y (V y Y)
  obtain ⟨x,X,U⟩:=half (G.good.restrict i) J (by decide) (by decide) R
  have K:=L _ (put_lt i X) (V x X)
  rw [load_step G.good.lip] at K
  norm_num only [Nat.reducePow,Nat.reduceAdd] at U
  omega

end Torus.Pencil.Arbor.Depth.Linden
