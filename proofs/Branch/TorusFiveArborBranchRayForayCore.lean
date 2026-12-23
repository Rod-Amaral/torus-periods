import TorusFiveArborBranchRayForayStripes
namespace Torus.Pencil.Arbor.Depth.BranchRay.Foray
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

theorem missing (G:Cup a b d M z f)
    (L:3*M<6*(a+1)+Reserve.penalty a) (S:Solid 3 (a+1) (f ∘ put i) A)
    (I:i≠l) (J:i≠h) (K:l≠h) (X:2*q<3^(a+1)) (Y:matrix f (a+1) l A≤q):
    Solid 3 (a+1) (f ∘ put h) A:=by
  intro x U
  by_contra V
  let B:=f (put h x)
  have D:A≠B:=Ne.symm V
  obtain ⟨C,E,F₁⟩:=Torus.Pencil.Trio.other D
  have P:0<matrix f (a+1) h B:=Wave.present_iff.mp ⟨x,U,rfl⟩
  have :=G.single L S J D F₁.symm E.symm P I K.symm
  omega

theorem over_low (G:Cup a b d M z f)
    (L:3*M<6*(a+1)+Reserve.penalty a) (S:Solid 3 (a+1) (f ∘ put i) A)
    (I:i≠l) (J:i≠h) (K:l≠h) (R:r≠0)
    (X:2*q<3^(a+1))
    (W:∀x<3^(a+2),f x=A → load (a+2) (d+1) r z x≤q) (V:matrix f (a+1) l A≤q):False:=by
  have T:=missing G L S I J K X V
  have Y:matrix f (a+1) h A=3^(a+1):=full_size T
  have Z:matrix f (a+1) i A=3^(a+1):=full_size S
  have E:=G.major L S
  rw [sum_total _ _ _ I J K] at E
  let g:=tint 3 (d+1) z
  have D:=pace G L S I J K R X W
  have D':=pace G L T K.symm J.symm I.symm R X W
  rw [Z.trans Y.symm] at D'
  have H:=limit G.tint I J K W
  exact low X ((stripe_sum (a+1) f g A i).trans Z) (shifted_sum f g A l (a+1) (r*(l-i)))
    ((shifted_sum f g A h (a+1) (r*(h-i))).trans Y) (congrArg (fun m=>matrix f (a+1) l A+m)
      Y.symm) V (by omega) (D 0) (D 1) (D 2) (D' (0+r*(h-i))) (D' (1+r*(h-i))) (D' (2+r*(h-i))) (H 0) (H 1) (H 2)

theorem over_half (G:Cup a b d M z f)
    (L:3*M<6*(a+1)+Reserve.penalty a) (S:Solid 3 (a+1) (f ∘ put i) A) (R:r≠0)
    (X:2*q<3^(a+1))
    (W:∀x<3^(a+2),f x=A → load (a+2) (d+1) r z x≤q):False:=by
  obtain ⟨l,h,I,J,K⟩:∃l h:F,i≠l ∧ i≠h ∧ l≠h:=
    ⟨i+1,i-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) i⟩
  have U:=lt_of_not_ge (over_low G L S I J K R X W)
  have V:=lt_of_not_ge (over_low G L S J I K.symm R X W)
  have Z:matrix f (a+1) i A=3^(a+1):=full_size S
  let g:=tint 3 (d+1) z
  have D:=pace G L S I J K R X W
  have H:=limit G.tint I J K W
  exact high X ((stripe_sum (a+1) f g A i).trans Z) (shifted_sum f g A l (a+1) (r*(l-i)))
    (shifted_sum f g A h (a+1) (r*(h-i))) rfl U V (D 0) (D 1) (D 2) (H 0) (H 1) (H 2)

end Torus.Pencil.Arbor.Depth.BranchRay.Foray
