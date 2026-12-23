import TorusFiveArborBranchRayInletDeck
namespace Torus.Pencil.Arbor.Depth.BranchRay.Inlet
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

theorem nine (G:Cup 2 3 3 5 z f)
    (S:Solid 3 3 (f ∘ put i) A) (E:groupSize 3 4 f A=63) (I:i≠l) (U:A≠B):
    matrix f 3 l B=0 ∨ matrix f 3 l B=9:=by
  by_cases L:matrix f 3 l B=0
  · exact .inl L
  right
  obtain ⟨h,J,K⟩:=Torus.Pencil.Trio.other I
  let r:=(B-A)/(l-i)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr U.symm) (sub_ne_zero.mpr I.symm)
  have V:A+r*(l-i)=B:=by rw [show r*(l-i)=B-A by exact div_mul_cancel₀ _ (sub_ne_zero.mpr I.symm),add_sub_cancel]
  have C:A≠A+r*(h-i):=Ne.symm (by simpa using mul_ne_zero R (sub_ne_zero.mpr K))
  have D:B≠A+r*(h-i):=by
    rw [←V]
    exact fun W=>J.symm (sub_left_inj.mp (mul_left_cancel₀ R (add_left_cancel W)))
  have P:=(G.single (by decide) S I U C D (Nat.pos_of_ne_zero L) K.symm J.symm).1
  have W:=Guyot.rays G S one_ne_zero
  have X:=Guyot.rays G S (by decide:(2:F)≠0)
  have M:=Passage.full_sums f A i 3
  have N:matrix f 3 i A=27:=full_size S
  have Y:Matrix.rays (matrix f 3) i A r=9:=by
    norm_num only [Nat.reducePow,Nat.reduceAdd] at *
    rcases (show ∀r:F,r≠0 → r=1 ∨ r=2 by decide) r R with Y|Y <;> rw [Y] <;>omega
  rw [rays_ext _ I K.symm J.symm,V,P,add_zero] at Y
  exact Y

theorem cards (G:Cup 2 3 3 5 z f)
    (S:Solid 3 3 (f ∘ put i) A) (E:groupSize 3 4 f A=63) (I:i≠l):
    (∀u:F,Packed (f ∘ put l) u) ∧ (matrix f 3 l A=18 ∨ matrix f 3 l A=27):=by
  obtain ⟨B,C,X,Y,Z⟩:∃B C:F,A≠B ∧ A≠C ∧ B≠C:=
    ⟨A+1,A-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) A⟩
  have P (u:F) (K:A≠u):Packed (f ∘ put l) u:=by
    rcases Inlet.nine G S E I K with L|L
    · exact pack_zero L
    exact Inlet.packed G S I K L
  have Q:=pack_three X Y Z (P _ X) (P _ Y)
  refine ⟨Q,?_⟩
  obtain ⟨v,V⟩:=deck_high (G.good.restrict l) (G.tint.down G.good.lip l) Q
  change 10≤matrix f 3 l v at V
  have L:A=v:=by
    by_contra D
    have :=Inlet.nine G S E I D
    omega
  rw [←L] at V
  have :=Inlet.nine G S E I X
  have :=Inlet.nine G S E I Y
  have :=Ferry.total f 3 l X Y Z
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Inlet
