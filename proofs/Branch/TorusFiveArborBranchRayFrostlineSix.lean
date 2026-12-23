import TorusFiveArborBranchRayFrostlineMissing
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

theorem dry (V:¬busy M₁ i A):
    ∃r:F,r≠0 ∧ Matrix.rays M₁ i A (-r)=0:=by
  by_cases K:0<Matrix.rays M₁ i A 1
  · have E:¬0<Matrix.rays M₁ i A 2:=fun L=>V ⟨K,L⟩
    exact ⟨1,one_ne_zero,by rw [show -(1:F)=2 by decide];omega⟩
  exact ⟨2,by decide,by rw [show -(2:F)=1 by decide];omega⟩

theorem six_false (G:Focus z f i h o A) (K:matrix (f ∘ put i) 2 h A=6)
    (Q:SixCase (matrix (f ∘ put i) 2) h A):False:=by
  have U:12≤matrix f 3 i A:=by unfold matrix;rw [matrix_sum (f ∘ put i) 2];exact Q.low
  obtain ⟨B,O,V⟩:=Q.other
  have Z:10≤matrix f 3 i B:=by unfold matrix;rw [matrix_sum (f ∘ put i) 2];exact V
  have M:5≤matrix (f ∘ put i) 2 h A:=by omega
  by_cases Y:busy (matrix f 3) i A
  · have :=(G.lower M (by omega)).2 U K.ge
    have :=fee_three G M
    have :=G.ceiling M (by omega) Q.bridge Y
    omega
  obtain ⟨r,R,D⟩:=dry Y
  have :=(G.single M (by omega) R D).2.2.2 U K.ge B O
  omega

theorem five_busy (G:Focus z f i h o A) (K:matrix (f ∘ put i) 2 h A=5)
    (Q:FiveCase (f ∘ put i) h A o):busy (matrix f 3) i A:=by
  by_contra Y
  obtain ⟨r,R,D⟩:=dry Y
  by_cases T:14≤matrix f 3 i A
  · exact G.missing K T R D
  have U:sumcol (matrix (f ∘ put i) 2) A≤13:=by
    rw [←matrix_sum];unfold matrix at T;norm_num only [Nat.reduceAdd];omega
  obtain ⟨B,O,V⟩:=Q.thirteen U
  have X:11≤matrix f 3 i A:=by unfold matrix;rw [matrix_sum (f ∘ put i) 2];exact Q.low
  have :=(G.single K.ge X R D).2.2.1 B O
  rw [←matrix_sum] at V
  norm_num only [Nat.reduceAdd] at V
  unfold matrix at *
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Frostline
