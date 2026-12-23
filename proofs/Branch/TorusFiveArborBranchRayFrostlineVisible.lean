import TorusFiveArborBranchRayFrostlineFocus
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

theorem watch (H:Feasible 3 (m+2) n z) (T:Tint 3 (m+2) d z f)
    (P:PartialPrefix 3 (m+1) d (child z i) (f ∘ put i) A) (R:r≠0)
    (M:0<Matrix.rays (matrix f (m+1)) i A r):
    Screened m d (child z i) (f ∘ put i) A r:=by
  obtain ⟨l,I,V⟩:∃l:F,i≠l ∧ 0<matrix f (m+1) l (A+r*(l-i)):=by
    have I:i≠i+1:=by simp
    have J:i≠i-1:=Ne.symm (by simp)
    have K:i+1≠i-1:=(show ∀i:F,i+1≠i-1 by decide) i
    rw [rays_ext _ I J K] at M
    rcases Nat.add_pos_iff_pos_or_pos.mp M with N|N
    · exact ⟨_,I,N⟩
    exact ⟨_,J,N⟩
  unfold matrix groupSize at V
  obtain ⟨x,X⟩:=card_pos.mp V
  obtain ⟨Y,C⟩:=mem_filter.mp X
  exact Fern.screen (f:=f) (i:=i) (l:=l) (a:=0) (m:=m)
    (by simpa only [zero_add] using H) (by simpa only [zero_add] using T) I R
    (B:=A+r*(l-i)) (by ring) (by rw [zero_add];exact mem_range.mp Y) C
    (Reciprocal.Block.same 3 (m+1) (child z i)) P

def Sees (z:ℕ→ℤ) (f:ℕ→F) (A:F):Prop:=∀r:F,r≠0 → Screened 2 3 z f A r

theorem seen (G:Layer 3 3 6 z f) (W:Orchard.Mixed 3 f)
    (V:busy (matrix f 3) i A):Sees (child z i) (f ∘ put i) A:=by
  intro r R
  exact watch G.good G.tint (agree_digit (G.down W i).tint A)
    R (Peak.positive (M:=matrix f 3) (i:=i) (A:=A) V R)

theorem forced (W:Sees z f A)
    (P:PartialPrefix 3 3 3 z f A) (H:Lip 3 z)
    (U:PartialPrefix 3 2 3 (child z i) (f ∘ put i) A)
    (V:PartialPrefix 3 2 3 (child z l) (f ∘ put l) A)
    (N:i≠l) (M:9<matrix f 2 i A+matrix f 2 l A)
    (X:x<3^2) (C:f (put i x)=A) (Y:y<3^2) (D:f (put l y)=A):
    tint 3 3 z (put l y)=tint 3 3 z (put i x):=by
  apply Fern.enough W (Ne.symm N)
  rw [as_bin,as_bin,(pin H P U X C).sum,(pin H P V Y D).sum,add_comm]
  exact M

end Torus.Pencil.Arbor.Depth.BranchRay.Frostline
