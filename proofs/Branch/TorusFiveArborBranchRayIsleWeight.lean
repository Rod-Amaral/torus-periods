import TorusFiveArborBranchRayIsleView
namespace Torus.Pencil.Arbor.Depth.BranchRay.Isle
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
open Torus.Pencil.Arbor.Depth.BranchRay.Harbor
open Torus.Pencil.Arbor.Depth.BranchRay.Haven
open Torus.Pencil.Arbor.Depth.BranchRay.Peak
open Torus.Pencil.Arbor.Depth.BranchRay.Horizon
open Torus.Pencil.Arbor.Depth.BranchRay.Inlet

theorem sparse (H:Feasible 3 (b+2) n z) (T:Tint 3 (b+2) (d+1) z f)
    (S:Solid 3 (b+1) (f ∘ put i) A) (I:i≠l) (U:A≠B)
    (P:3^a<matrix f (b+1) l B) (Q:Tint 3 (b+1) (d+1) (child z i) g)
    (L:3^(b+1)<3*matrix g b h U₀+2*matrix f (b+1) l B):3^a∣matrix g b h U₀:=by
  let r:=(B-A)/(l-i)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr U.symm) (sub_ne_zero.mpr I.symm)
  have K:B-A=r*(l-i):=(div_mul_cancel₀ _ (sub_ne_zero.mpr I.symm)).symm
  have E:matrix f (b+1) l B≤Matrix.rays (matrix f (b+1)) i A r:=by
    obtain ⟨j,J,N⟩:=Torus.Pencil.Trio.other I
    rw [rays_ext _ I N.symm J.symm,show A+r*(l-i)=B by rw [←K];ring]
    omega
  have V:0<Matrix.rays (matrix f (b+1)) i A r:=lt_trans (by positivity) (P.trans_le E)
  have J:h≠h+1:=by simp
  have N:h≠h-1:=Ne.symm (by simp)
  have Z:h+1≠h-1:=(show ∀h:F,h+1≠h-1 by decide) h
  have X:=Foray.line_eq H T S R V Q h U₀
  rw [rays_ext _ J N Z] at X
  by_cases W:matrix g b (h+1) (U₀+r*(h+1-h))=0
  · exact Isle.mass H T S I K R P Q J W
  by_cases Y:matrix g b (h-1) (U₀+r*(h-1-h))=0
  · exact Isle.mass H T S I K R P Q N Y
  have :=Foray.cell_cost H T S R V Q (Nat.pos_of_ne_zero W)
  have :=Foray.cell_cost H T S R V Q (Nat.pos_of_ne_zero Y)
  rw [pow_succ'] at L
  omega

theorem limit729 (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (S:Solid 3 5 (f ∘ put i) A) (Q:Tint 3 5 4 (child z i) g)
    (L:75≤matrix g 4 h U₀) (I:i≠l) (U:A≠B):matrix f 5 l B≤9:=by
  by_contra! P
  have K:=Isle.sparse (a:=2) (h:=h) (U₀:=U₀) H T S I U P Q (by
    norm_num only [Nat.reducePow,Nat.reduceAdd];omega)
  apply Passage.fresh H (prefix_tint T) Q h U₀
  exact Groups.enough (by change 3^4≤matrix g 4 h U₀;omega)

theorem mass711 (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (S:Solid 3 5 (f ∘ put i) A) (Q:Tint 3 5 4 (child z i) g)
    (L:75≤matrix g 4 h U₀):711≤groupSize 3 6 f A:=by
  by_contra! P
  obtain ⟨l,B,I,U,V⟩:=Guyot.outside (q:=9) H T S (by omega)
  exact V.not_ge (Isle.limit729 H T S Q L I U)
end Torus.Pencil.Arbor.Depth.BranchRay.Isle
