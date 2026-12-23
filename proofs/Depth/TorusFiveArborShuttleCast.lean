import TorusFiveArborShuttleCover
namespace Torus.Pencil.Arbor.Depth.Shuttle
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
open Torus.Pencil.Arbor.Depth.Jetty
variable {N₀ T₀ K₀ B₀:ℕ}
open Torus.Pencil.Arbor.Depth.Spire
open Torus.Pencil.Arbor.Depth.Chord
variable {U₁ U₂ U₃ : Finset ℕ} {a₀ b₀ p₀:F}
set_option synthInstance.maxSize 20000
set_option maxHeartbeats 32000000
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Pillar
open Torus.Pencil.Arbor.Depth.Shoal
variable {b₁' b₂' t₁ t₂: F} {u₄:ℤ}

theorem adjust (P:Chord.Near k d q z x y) (D:(3:ℤ)^k∣(w:ℤ)-q):
    Chord.Near k d w z x y:=by
  have K:((3:ℕ):ℤ)^0∣(y:ℤ)-x:=by simp
  rw [←zero_add k] at P ⊢
  exact change_slope K P D

theorem Spray.all_cast (P:Spray m d r z x U) (H:Feasible 3 (m+1) n z)
    (R:r≠0) (Q:(q:F)=r) (L:k≤m+1):
    ∃y∈U,Chord.Near k d q z x y:=by
  let w:=q%3^(m+1)
  have D:(3:ℤ)^(m+1)∣(q:ℤ)-w:=by
    suffices (w:ℕ)≡q [MOD 3^(m+1)] by
      rw [Nat.modEq_iff_dvd,Nat.cast_pow] at this
      exact this
    exact Nat.mod_mod _ _
  have K:(w:F)=r:=by
    have B:((3:ℕ):ℤ)∣(q:ℤ)-w:=(dvd_pow_self _ (by omega:m+1≠0)).trans D
    rw [←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast] at B
    exact B.trans Q
  obtain ⟨y,Y,W⟩:=P.all H R w (mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),K⟩)
  exact ⟨y,Y,(adjust W D).trim L⟩

def bump (k q:ℕ) (u:F):ℕ:=q+3^k*u.val

theorem bump_cast (K:0<k) (q:ℕ) (u:F):((bump k q u:ℕ):F)=q:=by
  simp [bump,show (3:F)=0 by decide,K.ne']

theorem digit (w:ℤ): (3:ℤ)∣(((w:F).val:ℤ)-w):=by
  change ((3:ℕ):ℤ)∣_
  rw [←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
  simp

end Torus.Pencil.Arbor.Depth.Shuttle
