import TorusFiveArborShuttleDigit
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

theorem apart (Q:(q:F)≠0) (X:(u:ℤ)-x=3^k*u₄)
    (J:¬(3:ℤ)^(k+1)∣(u:ℤ)-x) (I:i≠l) (P:i≠h) (V:l≠h):
    -((q:F)*(u₄:F))/(l-i) ≠ -((q:F)*(u₄:F))/(h-i):=by
  have K:(u₄:F)≠0:=by
    intro W
    have H:((3:ℕ):ℤ)∣u₄:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp W
    exact J (by rw [X,pow_succ];exact mul_dvd_mul_left _ H)
  intro L
  have E:=(div_eq_div_iff (sub_ne_zero.mpr I.symm) (sub_ne_zero.mpr P.symm)).mp L
  have U:=mul_left_cancel₀ (neg_ne_zero.mpr (mul_ne_zero Q K)) E
  exact V (sub_left_inj.mp U.symm)

theorem cycle (P Q:F→Prop) (D:t₁≠t₂) (H:∀u:F,P (u+t₁) ∨ Q (u+t₂))
    (W:∀u:F,P u → Q u → False) (K:∃u:F,P u) (L:∃u:F,Q u):False:=by
  have f (u:F) (A:P u):P (u+(t₁-t₂)):=by
    have :=H (u-t₂)
    rw [sub_add_cancel] at this
    rw [show u+(t₁-t₂)=u-t₂+t₁ by ring]
    exact this.resolve_right (W _ A)
  obtain ⟨u,U⟩:=K
  obtain ⟨v,V⟩:=L
  have T:∀u v a:F,a≠0 → v=u ∨ v=u+a ∨ v=u+a+a:=by decide
  rcases T u v _ (sub_ne_zero.mpr D) with rfl|rfl|rfl
  · exact W _ U V
  · exact W _ (f _ U) V
  exact W _ (f _ (f _ U)) V

def beam (k d q:ℕ) (z:ℕ→ℤ) (x:ℕ) (U:Finset ℕ) (l t:F):Prop:=
  ∃y∈U,(y:F)=l ∧ Chord.Near (k+1) d (bump k q t) z x y

theorem moving_beam (K:0<k) (X:(u:ℤ)-x=3^k*u₄)
    (Z:(3:ℤ)^(k+1+d)∣z u-z x)
    (I:i≠l) (M:(x:F)=i) (Y:y∈U) (F₁:(y:F)=l)
    (H:Chord.Near (k+1) d (bump k q t₁) z u y):
    beam k d q z x U l (t₁+ -((q:F)*(u₄:F))/(l-i)):=by
  refine ⟨y,Y,F₁,shift K X Z ?_ H⟩
  rw [F₁,M,add_sub_cancel_left,div_mul_cancel₀ _ (sub_ne_zero.mpr I.symm),neg_add_cancel]

end Torus.Pencil.Arbor.Depth.Shuttle
