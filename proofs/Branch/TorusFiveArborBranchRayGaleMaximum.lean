import TorusFiveArborBranchRayGaleExterior
namespace Torus.Pencil.Arbor.Depth.BranchRay.Gale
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

theorem sparse (S:Solid 3 5 (f ∘ put i) A) (L:groupSize 3 6 f A+4*q<729):
    ∃l B:F,i≠l ∧ A≠B ∧ q<matrix f 5 l B:=by
  obtain ⟨l,h,I,J,K⟩:∃l h:F,i≠l ∧ i≠h ∧ l≠h:=
    ⟨i+1,i-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) i⟩
  obtain ⟨B,C,X,Y,Z⟩:∃B C:F,A≠B ∧ A≠C ∧ B≠C:=
    ⟨A+1,A-1,(show ∀A:F,A≠A+1 ∧ A≠A-1 ∧ A+1≠A-1 by decide) A⟩
  by_contra! R
  rw [sum_total _ _ _ I J K] at L
  have :=R _ _ I X
  have :=R _ _ I Y
  have :=R _ _ J X
  have :=R _ _ J Y
  have N:matrix f 5 i A=243:=full_size S
  have :=Ferry.total f 5 l X Y Z
  have :=Ferry.total f 5 h X Y Z
  omega

theorem variation (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (S:Solid 3 5 (f ∘ put i) A):∃r:F,r≠0 ∧ 0<Matrix.rays (matrix f 5) i A r:=by
  have L:groupSize 3 6 f A<729:=by
    by_contra! X
    have M:Solid 3 6 f A:=Groups.enough X
    exact Frostline.no_five H (fun x X y Y=>(T.diff X Y).mp ((M _ X).trans (M _ Y).symm))
  obtain ⟨l,B,I,U,P⟩:=sparse (q:=0) S (by omega)
  let r:=(B-A)/(l-i)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr U.symm) (sub_ne_zero.mpr I.symm)
  have K:B-A=r*(l-i):=(div_mul_cancel₀ _ (sub_ne_zero.mpr I.symm)).symm
  obtain ⟨h,J,N⟩:=Torus.Pencil.Trio.other I
  refine ⟨r,R,?_⟩
  rw [rays_ext _ I N.symm J.symm,←K,add_sub_cancel]
  omega

theorem balanced (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (S:Solid 3 5 (f ∘ put i) A) (Q:Tint 3 5 4 (child z i) g)
    (D:Binary 5 g U₀ V₀) (J:U₀≠V₀) (h:F):matrix g 4 h U₀=matrix g 4 0 U₀:=by
  obtain ⟨r,R,W⟩:=variation H T S
  obtain ⟨w,X,Y⟩:=Torus.Pencil.Trio.other J
  have V:groupSize 3 5 g w=0:=by
    by_contra! Z
    obtain ⟨x,L,P⟩:=Wave.present_iff.mpr (Nat.pos_of_ne_zero Z)
    rcases D x L with D|D
    · exact Y (P.symm.trans D)
    exact X (P.symm.trans D)
  have K:=one_sign R (Foray.line_eq H T S R W Q) J Y.symm X.symm V
  have K₁:=K 0
  have K₂:=K 1
  rw [zero_add] at K₁
  rw [show (1:F)+1=2 by decide] at K₂
  rcases Torus.Pencil.Trio.cases3 h with rfl|rfl|rfl <;>omega

end Torus.Pencil.Arbor.Depth.BranchRay.Gale
