import TorusFiveArborBranchRayHarborFull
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

theorem same (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (S:Solid 3 5 (f ∘ put i) A) (L:groupSize 3 6 f A<675) (I:i≠l):
    PartialPrefix 3 5 5 (child z l) (f ∘ put l) A:=by
  have P:¬Passage.Vary z f i A:=fun W=>L.not_ge (Guyot.varies H T S W)
  unfold Passage.Vary at P
  push Not at P
  obtain ⟨w,W⟩:=P
  intro x X C y Y D
  have E:=(dvd_sub (W l I.symm y Y D) (W l I.symm x X C))
  rw [sub_sub_sub_cancel_right,dy H.lip,show 6=5+1 by decide,pow_succ'] at E
  exact (mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)≠0)).mp E

theorem limit (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (S:Solid 3 5 (f ∘ put i) A) (L:groupSize 3 6 f A<675)
    (I:i≠l) (U:A≠B):matrix f 5 l B≤27:=by
  by_contra! R
  obtain ⟨h,J,K⟩:=Torus.Pencil.Trio.other I
  obtain ⟨C,V,Y⟩:=Torus.Pencil.Trio.other U
  have D:matrix f 5 l C=0:=by
    by_contra! W
    have :=(Grotto.peer H T S I K.symm J.symm U Y.symm V.symm (by omega)).1
    have :=(Grotto.peer H T S I K.symm J.symm Y.symm U V (Nat.pos_of_ne_zero W)).1
    have :=Ferry.total f 5 h U Y.symm V.symm
    exact L.not_ge (Guyot.pair H T S K.symm (Groups.enough
      (show 3^5≤matrix f 5 h A by omega)))
  have F₁ (u:F):matrix (f ∘ put l) 4 u C=0:=by
    by_contra! N
    obtain ⟨x,X,Q⟩:=Wave.present_iff.mpr (Nat.pos_of_ne_zero N)
    have E:0<matrix f 5 l C:=Wave.present_iff.mp ⟨_,put_lt u X,Q⟩
    omega
  have P:Panel (child z l) (f ∘ put l) A B C:=
    ⟨(Forge.top H T).down l,Harbor.same H T S L I,U,Y.symm,V.symm,F₁,
      Grotto.solid27 H T S I⟩
  exact R.not_ge P.total

/-- An entire fifth-trit class of size 243 forces at least 675 matches. -/
theorem mass675 (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (S:Solid 3 5 (f ∘ put i) A):675≤groupSize 3 6 f A:=by
  by_contra! L
  obtain ⟨l,B,I,U,V⟩:=Guyot.outside (q:=27) H T S (by omega)
  exact V.not_ge (Harbor.limit H T S L I U)
end Torus.Pencil.Arbor.Depth.BranchRay.Harbor
