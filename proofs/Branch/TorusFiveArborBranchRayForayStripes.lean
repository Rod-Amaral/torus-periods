import TorusFiveArborBranchRayForayNumeric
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

theorem whole (S:Solid 3 m (f ∘ put i) A) (B:F):
    stripe m f g A i B=groupSize 3 m (g ∘ put i) B:=by
  unfold stripe Fern.band pocket
  rw [filter_image,card_image_of_injective _ (put_injective i),filter_filter]
  apply congrArg card
  apply filter_congr
  intro x X
  exact and_iff_right (S _ (mem_range.mp X))

theorem pace (G:Cup a b d M z f)
    (L:3*M<6*(a+1)+Reserve.penalty a) (S:Solid 3 (a+1) (f ∘ put i) A)
    (I:i≠l) (J:i≠h) (K:l≠h) (R:r≠0)
    (X:2*q<3^(a+1))
    (W:∀x<3^(a+2),f x=A → load (a+2) (d+1) r z x≤q) (B:F):
    Pace (3^(a+1)) (matrix f (a+1) l A+matrix f (a+1) h A)
      (stripe (a+1) f (tint 3 (d+1) z) A i B):=by
  rw [whole S]
  have E:=next_tint G.good.lip G.tint S
  refine ⟨?_,fun U Z=>minimum G L S I J K E U Z⟩
  by_contra! N
  have P:Solid 3 (a+1) (tint 3 (d+1) z ∘ put i) B:=Groups.enough N
  have D:Prefix 3 (a+1) (d+1) (child z i):=
    fun x V y Y=>(E.diff V Y).mp ((P x V).trans (P y Y).symm)
  have H:=G.good
  rw [show a+2+(b+(d+1)+1)=a+1+(b+1+d+1)+1 by omega] at H
  have Q:Silent 3 a (d+1+1) (child z i):=by
    apply prefixSilent (H.restrict i) D R
    apply D.gap (H.restrict i).lip
    intro x V
    have :=W _ (put_lt i V) (S _ V)
    rw [load_step G.good.lip] at this
    rw [pow_succ'] at X
    omega
  apply Forge.over (H.restrict i) (G.budget.down G.good (prefix_tint G.tint) i) L
  exact fun x V t B=>Q x V t (by omega)

theorem shifted_sum (f g:ℕ→F) (A i:F) (m:ℕ) (u:F):
    stripe m f g A i (0+u)+stripe m f g A i (1+u)+stripe m f g A i (2+u)=matrix f m i A:=by
  have K:=stripe_sum m f g A i
  rcases Torus.Pencil.Trio.cases3 u with rfl|rfl|rfl <;>
    simp only [zero_add,add_zero,show (1:F)+1=2 by decide,
      show (1:F)+2=0 by decide,show (2:F)+1=0 by decide,show (2:F)+2=1 by decide] <;> omega

theorem limit (T:Tint 3 (m+1) d z f) (I:i≠l) (J:i≠h) (K:l≠h)
    (W:∀x<3^(m+1),f x=A → load (m+1) (d+1) r z x≤q) (B:F):
    let M:=stripe m f (tint 3 (d+1) z) A
    Cap3 q (M i B) (M l (B+r*(l-i))) (M h (B+r*(h-i))):=by
  intro M
  have U (i B:F) (P:0<M i B):Matrix.rays M i B r≤q:=by
    obtain ⟨x,X,C,D⟩:=stripe_point P
    exact (stripe_load T X C D r).trans (W _ (put_lt i X) C)
  refine ⟨?_,?_,?_⟩
  · intro P
    rw [←rays_ext M I J K]
    exact U _ _ P
  · intro P
    have :=U _ _ P
    rw [rays_ext M I.symm K J,show B+r*(l-i)+r*(i-l)=B by ring,
      show B+r*(l-i)+r*(h-l)=B+r*(h-i) by ring] at this
    exact this
  intro P
  have :=U _ _ P
  rw [rays_ext M J.symm K.symm I,show B+r*(h-i)+r*(i-h)=B by ring,
    show B+r*(h-i)+r*(l-h)=B+r*(l-i) by ring] at this
  exact this

end Torus.Pencil.Arbor.Depth.BranchRay.Foray
