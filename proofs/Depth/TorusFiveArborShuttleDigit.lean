import TorusFiveArborShuttleCast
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

theorem extend_bump (P:Spray m d r z x U) (Y:y∈U)
    (Q:Chord.Near k d q z x y):
    ∃t:F,Chord.Near (k+1) d (bump k q t) z x y:=by
  obtain ⟨_,E,T⟩:=P.point y Y
  obtain ⟨w,_,_,V⟩:=Sector.extend E T (by omega:0<k+1)
  have D:(3:ℤ)^k∣(w:ℤ)-q:=Sector.precise E Q (BranchRay.trim V (by omega))
  obtain ⟨c,C⟩:=D
  refine ⟨c,adjust V ?_⟩
  obtain ⟨a,L⟩:=digit c
  simp only [bump,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
  refine ⟨a,?_⟩
  linear_combination -C + (3:ℤ)^k * L

theorem shift (K:0<k) (X:(u:ℤ)-x=3^k*u₄)
    (Z:(3:ℤ)^(k+1+d)∣z u-z x)
    (L:(t₂-t₁)*((y:F)-x)+(q:F)*(u₄:F)=0)
    (H:Chord.Near (k+1) d (bump k q t₁) z u y):
    Chord.Near (k+1) d (bump k q t₂) z x y:=by
  let c:ℤ:=(t₂.val:ℤ)-t₁.val
  let e:ℤ:=c*((y:ℤ)-x)+(bump k q t₁:ℤ)*u₄
  have P:(3:ℤ)∣e:=by
    change ((3:ℕ):ℤ)∣e
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [e,c,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val,
      bump_cast K]
    exact L
  have V:(3:ℤ)^(k+1+d)∣3^d*3^k*e:=by
    rw [add_comm (k+1) d,pow_add,pow_succ,mul_assoc]
    exact mul_dvd_mul_left _ (mul_dvd_mul_left _ P)
  have B:(bump k q t₂:ℤ)=(bump k q t₁:ℤ)+3^k*c:=by
    simp only [bump,c,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring
  unfold Chord.Near Tree.fits at H ⊢
  rw [Int.modEq_iff_dvd] at H ⊢
  have J:=dvd_sub (dvd_add H V) Z
  unfold e at J
  convert J using 1
  rw [B]
  linear_combination (3:ℤ)^d*(bump k q t₁:ℤ)*X

end Torus.Pencil.Arbor.Depth.Shuttle
