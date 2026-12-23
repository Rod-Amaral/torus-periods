import TorusFiveArborBranchRayHarborBound
namespace Torus.Pencil.Arbor.Depth.BranchRay.Harbor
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
open Torus.Pencil.Arbor.Depth.BranchRay.Frostline
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {σ:ℕ→ℕ} {Z:ℕ→ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Firth
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ m₁ m₂ m₃:ℕ}
open Torus.Pencil.Arbor.Depth.BranchRay.Fen
open Torus.Pencil.Arbor.Depth.Shoal
open Torus.Pencil.Arbor.Depth.BranchRay.Ferry
open Torus.Pencil.Arbor.Depth.BranchRay.Forest
open Torus.Pencil.Arbor.Depth.BranchRay.Forge
open Torus.Pencil.Arbor.Depth.BranchRay.Foray
open Torus.Pencil.Arbor.Depth.BranchRay.Glen
open Torus.Pencil.Arbor.Depth.BranchRay.Moment
open Torus.Pencil.Arbor.Depth.BranchRay.Glass
open Torus.Pencil.Arbor.Depth.Confluence
open Torus.Pencil.Arbor.Depth.BranchRay.Gate
open Torus.Pencil.Arbor.Depth.BranchRay.Gulf
open Torus.Pencil.Arbor.Depth.BranchRay.Glade
open Torus.Pencil.Arbor.Depth.BranchRay.Grotto
variable {δ:ℕ}
open Torus.Pencil.Arbor.Depth.BranchRay.Gale
open Torus.Pencil.Arbor.Depth.BranchRay.Guyot
open Torus.Pencil.Arbor.Depth.Reciprocal

theorem down (H:Lip 3 z) (P:PartialPrefix 3 (m+1) (d+1) z f A) (i:F):
    PartialPrefix 3 m d (child z i) (f ∘ put i) A:=by
  intro x X C y Y D
  have E:=P _ (put_lt i X) C _ (put_lt i Y) D
  rw [dy H,pow_succ'] at E
  exact (mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)≠0)).mp E

theorem pair_no (D:Pair81 z f i l h A B C)
    (P:PartialPrefix 3 4 4 z f A):False:=by
  have H:=D.grid.good
  have V:=down H.lip P i
  have K:Prefix 3 3 3 (child z i):=fun _ X _ Y=>V _ X (D.core _ X) _ Y (D.core _ Y)
  apply Glen.disperse D _ K
  have L (o:F):matrix (f ∘ put l) 2 o A≤6:=by
    by_contra! R
    have Q:Ferry.Stage z f:=⟨D.grid.good,D.grid.tint,D.grid.budget⟩
    obtain ⟨u,S⟩:=Q.seven R
    have E:=down (Lip.sub H.lip l) (down H.lip P l) u
    have Z:Prefix 3 2 2 (localz z l u):=fun _ X _ Y=>E _ X (S _ X) _ Y (S _ Y)
    exact Forge.leak D.grid D.il D.ih D.lh D.core D.swap.data.2.2 D.data.2.2
      ((by decide:10≤14).trans D.swap.data.2.1) S
      (quiet_prefix (Lip.sub (Lip.sub H.lip l) u) Z)
  have :=L 0
  have :=L 1
  have :=L 2
  have :=(Glen.left_count D 0).1
  have T:matrix f 3 l A=matrix (f ∘ put l) 2 0 A+
      matrix (f ∘ put l) 2 1 A+matrix (f ∘ put l) 2 2 A:=
    by change groupSize 3 3 (f ∘ put l) A=_;rw [matrix_sum,sumcol]
  omega

theorem low (G:Cup 2 4 2 7 z f)
    (P:PartialPrefix 3 4 4 z f A) (S:Solid 3 3 (f ∘ put i) A)
    (U:A≠B):groupSize 3 4 f B≤9:=by
  obtain ⟨l,h,I,J,K⟩:∃l h:F,i≠l ∧ i≠h ∧ l≠h:=
    ⟨i+1,i-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) i⟩
  obtain ⟨C,V,Y⟩:=Torus.Pencil.Trio.other U
  have M:matrix f 3 i B=0:=by
    by_contra! Z
    obtain ⟨x,X,D⟩:=Wave.present_iff.mpr (Nat.pos_of_ne_zero Z)
    exact U ((S x X).symm.trans D)
  have :=Glass.limit G S I U
  have :=Glass.limit G S J U
  have L:¬(0<matrix f 3 l B ∧ 0<matrix f 3 h B):=
    fun Q=>pair_no (i:=i) (l:=l) (h:=h) (A:=A) (B:=B) (C:=C)
      ⟨G,I,J,K,U,Y.symm,V.symm,S,Q.1,Q.2⟩ P
  rw [sum_total _ _ _ I J K]
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Harbor
