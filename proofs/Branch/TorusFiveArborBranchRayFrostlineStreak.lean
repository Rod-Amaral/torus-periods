import TorusFiveArborBranchRayFrostlineArrange
import TorusFiveArborPorchCase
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

theorem line_limits {u v w:F→ℕ} (T:Cyclic 9 u v w)
    (K:5≤u α) (Z:11≤u 0+u 1+u 2)
    (V:v 0+v 1+v 2≤18) (W:w 0+w 1+w 2≤18):
    Limits (u 0+u 1+u 2) (u α) (v 0+v 1+v 2) (w 0+w 1+w 2):=by
  let β:F:=α+1
  let γ:F:=α-1
  let v₀:F:=-α
  let v₁:F:=-α-1
  let v₂:F:=-α-2
  have E₁:=ordered u (A:=α) (B:=β) (C:=γ) (by simp [β]) (Ne.symm (by simp [γ]))
    ((show ∀a:F,a+1≠a-1 by decide) α)
  have E₂:=ordered w (A:=v₀) (B:=v₁) (C:=v₂) ((show ∀a:F,-a≠-a-1 by decide) α)
    ((show ∀a:F,-a≠-a-2 by decide) α) ((show ∀a:F,-a-1≠-a-2 by decide) α)
  rw [←E₁] at Z ⊢
  rw [←E₂] at W ⊢
  apply arithmetic Z K V W
  all_goals apply T
  all_goals dsimp only [β,γ,v₀,v₁,v₂]
  all_goals generalize α=α₁; revert α₁;decide

theorem ties (H:Lip 3 z)
    (Q:PartialPrefix 3 2 3 (child (child z i) h) ((f ∘ put i) ∘ put h) A)
    (X:x<3^2) (C:f (put i (put h x))=A) (Y:y<3^2) (D:f (put i (put h y))=A) (r:F):
    lifted 3 r z (put i (put h y))=lifted 3 r z (put i (put h x)):=by
  have K:(3:ℤ)^5∣adjusted 3 r z (put i (put h y))-adjusted 3 r z (put i (put h x)):=by
    unfold adjusted
    rw [sub_sub_sub_comm,←mul_sub,dy H,dy (Lip.sub H i),dx,dx]
    obtain ⟨u,M⟩:=Q _ X C _ Y D
    rw [M]
    exact ⟨u-r.val*((y:ℤ)-x),by push_cast;ring⟩
  exact Pure.z_tint ((pow_dvd_pow _ (by decide:4≤5)).trans K) K

theorem streak (H:Lip 3 z)
    (Q:PartialPrefix 3 2 3 (child (child z i) h) ((f ∘ put i) ∘ put h) A)
    (N:0<matrix (f ∘ put i) 2 h A) (r:F):
    ∃α:F,matrix (f ∘ put i) 2 h A≤stripe 3 f (lifted 3 r z) A i α:=by
  unfold matrix groupSize at N ⊢
  obtain ⟨x,X⟩:=card_pos.mp N
  obtain ⟨X₁,C⟩:=mem_filter.mp X
  refine ⟨lifted 3 r z (put i (put h x)),?_⟩
  rw [as_bin,←card_image_of_injective _ (put_injective h)]
  apply card_le_card
  intro u U
  obtain ⟨y,Y,rfl⟩:=mem_image.mp U
  obtain ⟨L,D⟩:=mem_filter.mp Y
  exact mem_filter.mpr ⟨mem_range.mpr (put_lt h (mem_range.mp L)),D,
    ties H Q (mem_range.mp X₁) C (mem_range.mp L) D r⟩

theorem pooled (G:Layer 3 3 6 z f) (W:Orchard.Mixed 3 f)
    (Q:PartialPrefix 3 2 3 (child (child z i) h) ((f ∘ put i) ∘ put h) A)
    (N:5≤matrix (f ∘ put i) 2 h A) (V:11≤matrix f 3 i A)
    (I:i≠l) (J:i≠e) (K:l≠e) (R:r≠0) (D:B-A=r*(l-i)) (E:C-A=r*(e-i)):
    Limits (matrix f 3 i A) (matrix (f ∘ put i) 2 h A) (matrix f 3 l B) (matrix f 3 e C):=by
  obtain ⟨α,P⟩:=streak G.good.lip Q (by omega) r
  let g:=lifted 3 r z
  have H:Cyclic 9 (stripe 3 f g A i) (stripe 3 f g B l) (stripe 3 f g C e):=
    cycle G.good G.tint I J K R D E
  have L:=line_limits H (N.trans P) (by rw [stripe_sum];exact V)
    (by rw [stripe_sum];exact Landing.all18 G W _ _)
    (by rw [stripe_sum];exact Landing.all18 G W _ _)
  rw [stripe_sum,stripe_sum,stripe_sum] at L
  exact ⟨L.1,L.2.1,L.2.2.1,fun U Y=>L.2.2.2 U (Y.trans P)⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Frostline
