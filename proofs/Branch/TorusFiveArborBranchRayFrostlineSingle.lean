import TorusFiveArborBranchRayFrostlineExterior
namespace Torus.Pencil.Arbor.Depth.BranchRay.Frostline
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
open Torus.Pencil.Arbor.Depth.Quorum
open Torus.Pencil.Arbor.Depth.Chord
variable {l' C U₀ V₀:F} {N J₀ M M₀ b' x' y':ℕ}
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 5000
variable {V:Finset ℕ}
variable {L:F→Quorum.Poll} {D₀:Quorum.Poll}
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
open Torus.Pencil.Arbor.Depth.BranchRay.Zebra
variable {M₁:F→F→ℕ}
open Torus.Chain.Canopy.Last
open Torus.Pencil.Arbor.Depth.BranchRay.Fern
open Torus.Pencil.Arbor.Depth.BranchRay.Thicket
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.Jetty
variable {κ:F→F}
open Torus.Pencil.Arbor.Depth.BranchRay.Frost
open Torus.Pencil.Arbor.Depth.BranchRay.Floe
open Torus.Pencil.Arbor.Depth.BranchRay.Ice
open Torus.Pencil.Arbor.Depth.BranchRay.Rime
variable {u₀ v₀:ℤ} {I J O α β γ:F}
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Porch
variable {h₀ h₁:F}

theorem Focus.single (G:Focus z f i h o A) (K:5≤matrix (f ∘ put i) 2 h A)
    (U:11≤matrix f 3 i A) (R:r≠0) (Y:Matrix.rays (matrix f 3) i A (-r)=0):
    30≤exterior f i A ∧ 18≤Matrix.rays (matrix f 3) i A r ∧
    (∀B:F,B≠A → matrix f 3 i B≤12) ∧
    (12≤matrix f 3 i A → 6≤matrix (f ∘ put i) 2 h A → ∀B:F,B≠A → matrix f 3 i B≤9):=by
  have E:=volume f i A R
  have D:=G.pair K U R
  have J₁:matrix f 3 (i+1) A+matrix f 3 (i+1) (A+r)+matrix f 3 (i+1) (A-r)=27:=
    Peak.three_labels _ 3 A R
  have J₂:matrix f 3 (i-1) A+matrix f 3 (i-1) (A+r)+matrix f 3 (i-1) (A-r)=27:=
    Peak.three_labels _ 3 A R
  have L₁:=Landing.all18 G.layer G.mixed (i+1) A
  have L₂:=Landing.all18 G.layer G.mixed (i-1) A
  unfold Matrix.rays at Y E ⊢
  rw [←sub_eq_add_neg,sub_neg_eq_add] at Y E
  have M₁:9≤matrix f 3 (i+1) (A+r):=by omega
  have M₂:9≤matrix f 3 (i-1) (A-r):=by omega
  have D₁:=Matrix.rays_bound G.layer.good G.layer.tint
    (lt_of_lt_of_le (by decide:0<9) M₁) (neg_ne_zero.mpr R)
  have D₂:=Matrix.rays_bound G.layer.good G.layer.tint
    (lt_of_lt_of_le (by decide:0<9) M₂) (neg_ne_zero.mpr R)
  rw [Matrix.rays,show i+1+1=i-1 by exact (show ∀i:F,i+1+1=i-1 by decide) i,
    add_sub_cancel_right,show A+r+-r=A by ring,
    show A+r- -r=A-r by exact (show ∀A r:F,A+r- -r=A-r by decide) _ _] at D₁
  rw [Matrix.rays,sub_add_cancel,show i-1-1=i+1 by exact (show ∀i:F,i-1-1=i+1 by decide) i,
    show A-r+-r=A+r by exact (show ∀A r:F,A-r+-r=A+r by decide) _ _,
    show A-r- -r=A by ring] at D₂
  norm_num only [Nat.reducePow] at D₁ D₂
  have B₁:matrix f 3 i (A+r)≤matrix f 3 (i+1) (A+r):=by omega
  have B₂:matrix f 3 i (A-r)≤matrix f 3 (i-1) (A-r):=by omega
  have choices (B:F) (Y:B≠A):B=A+r ∨ B=A-r:=
    (show ∀A B r:F,r≠0 → B≠A → B=A+r ∨ B=A-r by decide) _ _ _ R Y
  unfold Limits at D
  refine ⟨by omega,by omega,?_,?_⟩
  · intro B Q;rcases choices B Q with rfl|rfl <;>omega
  intro L N B Q;rcases choices B Q with rfl|rfl <;>omega

end Torus.Pencil.Arbor.Depth.BranchRay.Frostline
