import TorusFiveArborJettySetup
import TorusFiveArborJettyVariation
namespace Torus.Pencil.Arbor.Depth.Jetty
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
open Torus.Pencil.Arbor.Depth.Survey
open Torus.Pencil.Arbor.Depth.Screen
open Torus.Pencil.Arbor.Depth.BranchRay.Vale
open Torus.Pencil.Arbor.Depth.BranchRay.Prism
open Zebra (pocket pocket_info pocket_size track)
variable {C₀: F} {j₀ D₀ : ℕ}
open Torus.Pencil.Arbor.Depth.Confluence
variable {C₁:F} {k₁ k₂:ℕ}

variable {E:F→ℕ}
open Torus.Pencil.Arbor.Depth.Orchard

def fee (f:ℕ→F) (A i:F):ℕ:=
  tax (groupSize 3 1 (f ∘ put (i+1)) A)+tax (groupSize 3 1 (f ∘ put (i-1)) A)

theorem fee_eq (d:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A i:F):extra (frame d z f A) i=fee f A i:=by
  simp only [extra,frame_sum,fee]

abbrev Verified:Prop:=∀M:F→F→ℕ,(∀j:F,Orchard.total (M j)≤3) → Lift M ∧ Top M

theorem upper_hit (H:Feasible 3 2 (2+(d+1)) z) (P:PartialPrefix 3 2 d z f A)
    (X:x<3^2) (C:f x=A) (K:2≤frame d z f A l B):
    ∃r:F, Matrix.rays (frame d z f A) l B r=0 ∧ 3≤Flow.toll 3 2 z x d r:=by
  obtain ⟨y,Y,U,V,r,E⟩:=double_hit H.lip P K
  have W:=cross_bins P Y U V r
  have J:=top_limit (d:=d) H.free (by omega) (put_lt l Y) r
  have Q:=toll_ge (put_lt l Y) (P _ X C _ (put_lt l Y) U) r
  rw [load_step H.lip] at J Q
  norm_num only [Nat.reduceAdd] at Q
  unfold frame
  exact ⟨r,by omega,by omega⟩

theorem at_end (Y:Verified) (H:Feasible 3 2 (2+((d+1)+1)) z)
    (P:PartialPrefix 3 2 (d+1) z f A) (Q:Prefix 3 1 d (child z i))
    (S:Solid 3 1 (f ∘ put i) A) (X:x<3^2) (C:f x=A):
    3+fee f A i≤need 2 0 (d+1) z x:=by
  let M:=frame (d+1) z f A
  have Z (r:F):Confluence.peak M r≤3:=
    (peak_bound H.lip P X C r).trans (ceiling X (fun _ U=>top_limit H.free (le_refl _) U _))
  have J:Orchard.total (M i)=3:=(frame_sum _ _ _ _ _).trans (full_size S)
  obtain ⟨l,u,K,V⟩:=(Y M (frame_bound _ _ _ _)).2 i J (pair H S Q) Z
  obtain ⟨r,R,W⟩:=upper_hit H P X C K
  have B:=V r R
  rw [zero_price,←rotate_sum _ r,add_assoc]
  change extra (frame (d+1) z f A) i≤_ at B
  rw [fee_eq] at B
  exact Nat.add_le_add W (B.trans (Nat.add_le_add (peak_bound H.lip P X C _) (peak_bound H.lip P X C _)))

end Torus.Pencil.Arbor.Depth.Jetty
