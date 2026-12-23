import TorusFiveArborLindenFixed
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

theorem transfer (L:Lip p z) (P:PartialPrefix p (a+1) d z φ α₁)
    (many:∀i:ZMod p,k≤groupSize p a (φ ∘ put i) α₁)
    (few:∀x<p^(a+1),φ x=α₁→2*load (a+1) d ρ z x<k) (i:ZMod p):
    PartialPrefix p a d (child z i) (φ ∘ put i) α₁:=by
  let S (j:ZMod p):=(range (p^a)).filter (fun u=>φ (put j u)=α₁)
  let g (j:ZMod p) (u:ℕ):=tint p d z (put j u)-ρ*j
  have B (j:ZMod p) (x:ℕ) (X:x∈S j):
      2*(∑l:ZMod p,∑y∈S l,if l≠j ∧ g l y=g j x then 1 else 0 : ℕ)<k:=by
    obtain ⟨U,C⟩:=mem_filter.mp X
    have H:=few _ (put_lt j (mem_range.mp U)) C
    rw [load_step L] at H
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (le_trans ?_ (Nat.le_add_right _ _))) H
    unfold cross
    apply sum_le_sum
    intro l _
    rw [sum_boole,sum_boole,Nat.cast_id,Nat.cast_id]
    apply card_le_card
    intro y Y
    obtain ⟨V,N,E⟩:=mem_filter.mp Y
    obtain ⟨W,D⟩:=mem_filter.mp V
    refine mem_filter.mpr ⟨W,N,?_⟩
    apply tint_match (U:=(put l y:ℤ)-put j x)
    · rw [Nat.zero_add]
      exact P _ (put_lt j (mem_range.mp U)) C _ (put_lt l (mem_range.mp W)) D
    · simp
    simp only [Nat.zero_add,Int.cast_sub,Int.cast_natCast,put_cast]
    unfold g at E
    linear_combination E
  intro x X C y Y D
  have M:=fixed k g S many B i x (mem_filter.mpr ⟨mem_range.mpr X,C⟩)
    y (mem_filter.mpr ⟨mem_range.mpr Y,D⟩)
  have W:=equal_tint (P _ (put_lt i X) C _ (put_lt i Y) D) (sub_left_inj.mp M)
  rw [dy L,pow_succ'] at W
  exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)).mp W

end Torus.Pencil.Arbor.Depth.Linden
