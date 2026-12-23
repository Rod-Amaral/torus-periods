import TorusFiveArborBranchRayZebraCross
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


theorem twin_fail (Q:Focus z f A B i l r) (S:Solid 3 4 (f ∘ put h) A) (I:h≠i):False:=by
  obtain ⟨ρ,R,x,X,L⟩:=Q.side.burst
  let u:=tint 3 5 z (put i x)
  have D:=rays_min Q S I R u
  have K₁:=price_side (i:=i) Q.node.tint X (Q.all _ X) (h:=i+1) (by simp) (r:=ρ)
    (U₀:=u+ρ) (by unfold u;ring)
  have K₂:=price_side (i:=i) Q.node.tint X (Q.all _ X) (h:=i-1) (by simp) (r:=ρ)
    (U₀:=u-ρ) (by unfold u;ring)
  have J:i+1≠i-1:=(show ∀i:F,i+1≠i-1 by decide) i
  have K:=Nat.add_le_add K₁ K₂
  rw [←sum_pair J] at K
  have P:45≤cross 4 5 ρ z i x:=
    D.trans (K.trans (sum_le_sum_of_subset (subset_univ _)))
  have V:=Q.node.margin 5 (by decide) (by decide) ρ R _ (put_lt i X) (Q.all _ X)
  rw [load_step Q.node.good.lip] at V
  norm_num only [Nat.reducePow] at V
  omega

theorem no_twin (G:Twin z f A B i h):False:=by
  obtain ⟨l,L,P⟩:=G.outer
  let r:=(A-B)/(i-l)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr G.node.ne) (sub_ne_zero.mpr (Ne.symm L))
  have E:A-B=r*(i-l):=(div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm L))).symm
  exact twin_fail (r:=r) ⟨G.toEnclosed,L,P,R,E⟩ G.mate G.ne

theorem no_enclosed (G:Enclosed z f A B i):False:=by
  obtain ⟨_,K⟩:=twin G
  exact no_twin K

theorem full729 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (V:Binary 6 f A B) (N:A≠B):ConstantClass 6 1 f:=by
  by_contra Q
  obtain ⟨_,_,_,K|K⟩:=twin729 H T V N Q <;>exact no_twin K

theorem frozen243 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (V:Binary 6 f A B) (N:A≠B):
    ∃x:ℕ,x<729 ∧ ∀y:ℕ,y<729→(3:ℤ)∣(y:ℤ)-x→(3:ℤ)^6∣z y-z x:=by
  obtain ⟨x,X,W⟩:=full729 H T V N
  exact ⟨x,X,fun y Y K=>(T.diff X Y).mp (W y Y (by rw [pow_one];exact K)).symm⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Zebra
