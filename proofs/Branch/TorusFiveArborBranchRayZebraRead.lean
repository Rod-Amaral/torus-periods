import TorusFiveArborBranchRayZebraArray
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


set_option synthInstance.maxSize 9000
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem finite_code:∀a b c:Fin 15,
    a.val+b.val+c.val=27 → 12≤max a.val (max b.val c.val) →
    100*max a.val (max b.val c.val)+min a.val (min b.val c.val)∈Peak.chart →
    10000*a.val+100*b.val+c.val∈codes:=by decide +kernel

theorem code_in {M:F→ℕ} (K:M 0+M 1+M 2=27) (Q:12≤top M) (L:top M≤14)
    (D:100*top M+lo M∈Peak.chart):code M∈codes:=by
  unfold top at L
  exact finite_code ⟨M 0,by omega⟩ ⟨M 1,by omega⟩ ⟨M 2,by omega⟩ K Q D

theorem code_entry (M:F→ℕ) (Q:M 0+M 1+M 2=27) (j:F):entry (code M) j=M j:=by
  have K:(10000*M 0+100*M 1+M 2)/100=100*M 0+M 1:=by omega
  rcases Torus.Pencil.Trio.cases3 j with rfl|rfl|rfl <;>
    simp [code,entry,K,show (2:F)≠0 by decide,show (2:F)≠1 by decide] <;>omega

theorem read_back (K:∀i:F,M i 0+M i 1+M i 2=27)
    (Q:∀u:F,Matrix.diagonal M u r=27):
    read (code (M 0)) (code (M 1)) r=M:=by
  funext j u
  rcases Torus.Pencil.Trio.cases3 j with rfl|rfl|rfl
  · simp [read,code_entry _ (K 0)]
  · simp [read,code_entry _ (K 1)]
  simp [read,show (2:F)≠0 by decide,show (2:F)≠1 by decide,
    code_entry _ (K 0),code_entry _ (K 1)]
  have Z:=Q (u+r)
  unfold Matrix.diagonal at Z
  rw [add_sub_cancel_right,
    show u+r+r=u-r from (show ∀u r:F,u+r+r=u-r by decide) u r] at Z
  omega

theorem result (K:∀i:F,M i 0+M i 1+M i 2=27)
    (Q:∀u:F,Matrix.diagonal M u r=27) (R:r≠0)
    (D:∀i:F,12≤top (M i) ∧ top (M i)≤14 ∧ 100*top (M i)+lo (M i)∈Peak.chart)
    (E:∀i:F,Paid M r i):Form M r:=by
  have W (i:F):code (M i)∈codes:=code_in (K i) (D i).1 (D i).2.1 (D i).2.2
  have V:=finite_read _ (W 0) _ (W 1) r R
  rw [read_back K Q] at V
  exact V (K 2) (D 2).1 (D 2).2.1 E

end Torus.Pencil.Arbor.Depth.BranchRay.Zebra
