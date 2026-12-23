import TorusFiveArborCypressCode
namespace Torus.Pencil.Arbor.Depth.Cypress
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

theorem Span.shared (G:Span z i l) (D:Lane (child z i) (paint z i))
    (W:Present 3 5 (paint z l) A):PartialPrefix 3 5 4 (child z i) (paint z i) A:=by
  obtain ⟨y,Y,U⟩:=W
  have K (x:ℕ) (X:x<3^5) (C:paint z i x=A):
      (3:ℤ)^5∣z (put l y)-z (put i x):=by
    obtain ⟨h,u,V,rfl⟩:=breakdown X
    obtain ⟨e,v,J,rfl⟩:=breakdown V
    apply reaches G.good (D.quiet h e) G.ne J Y
    exact equal_tint (p:=3) (m:=3) (G.sync _ X _ Y) (U.trans C.symm)
  intro x X C u V T
  have E:=dvd_sub (K _ X C) (K _ V T)
  rw [sub_sub_sub_cancel_left,dy G.good.lip,pow_succ'] at E
  exact (mul_dvd_mul_iff_left (by decide:(3:ℤ)≠0)).mp E

theorem Span.hit (G:Span z i l) (R:r≠0) (X:x<3^5) (C:paint z i x=A)
    (Q:Present 3 5 (paint z l) (A+r*(l-i))):load 5 3 r (child z i) x<81:=by
  obtain ⟨y,Y,W⟩:=Q
  apply strict G.good X Y G.ne R (G.sync _ X _ Y)
  change paint z l y - paint z i x=_
  rw [C,W,add_sub_cancel_left]

theorem Span.lane (G:Span z i l) (T:Active (root 3 z))
    (P:Orchard.Mixed 4 (paint z i)) (B:Orchard.Mixed 4 (paint z l)):
    Lane (child z i) (paint z i):=by
  refine ⟨G.good.restrict i,no_second G.good.lip G.good.free T i,G.colors,P,?_⟩
  intro A d L K
  have E:=B 0 A
  unfold Solid at E
  push Not at E
  obtain ⟨y,Y,W⟩:=E
  let r:=(paint z l (put (0:F) y)-A)/(l-i)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr W) (sub_ne_zero.mpr G.ne)
  obtain rfl:d=3:=by omega
  refine ⟨r,R,?_⟩
  intro x X C
  apply G.hit R X C
  refine ⟨put (0:F) y,put_lt (0:F) Y,?_⟩
  rw [show r*(l-i)=paint z l (put (0:F) y)-A from div_mul_cancel₀ _ (sub_ne_zero.mpr G.ne),add_sub_cancel]

end Torus.Pencil.Arbor.Depth.Cypress
