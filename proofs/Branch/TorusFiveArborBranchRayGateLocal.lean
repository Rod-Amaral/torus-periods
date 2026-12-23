import TorusFiveArborBranchRayGateForce
namespace Torus.Pencil.Arbor.Depth.BranchRay.Gate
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

theorem internal (G:Cup 2 4 2 7 z f)
    (S:Solid 3 3 (f ∘ put i) A) (R:r≠0)
    (T:PartialPrefix 3 4 4 z f A)
    (W:∀x<3^4,f x=A → load 4 4 r z x≤8):False:=by
  obtain ⟨l,h,I,J,K⟩:∃l h:F,i≠l ∧ i≠h ∧ l≠h:=
    ⟨i+1,i-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) i⟩
  have E:matrix f 3 i A=27:=full_size S
  have :=next15 G S I
  have :=next15 G S J
  have Q:=force G.good.lip T I J K W (by omega) (by omega) (by omega) (by omega)
  have H:=G.good.restrict i
  have P:Prefix 3 3 4 (child z i):=fun _ X _ Y=>Q _ X (S _ X) _ Y (S _ Y)
  have Z:Silent 3 2 5 (child z i):=by
    apply prefixSilent H P R
    apply P.gap H.lip
    intro x X
    have :=less G.good.lip W (v:=2) (by decide) i x X (S x X)
    norm_num only [Nat.reducePow,Nat.reduceAdd] at *
    omega
  apply Forge.over H (G.budget.down G.good (prefix_tint G.tint) i) (by decide)
  exact fun x X d D=>Z _ X _ (by omega)

theorem beside (G:Cup 3 3 3 7 z f)
    (S:Solid 3 3 ((f ∘ put i) ∘ put o) A) (I:i≠l) (J:i≠h) (K:l≠h):
    84≤matrix f 4 l A+matrix f 4 h A:=by
  have U (r:F) (R:r≠0):Matrix.rays (matrix f 4) i A r≤39:=by
    have X:=far G (by decide) S R
    rw [Matrix.rays] at X ⊢
    have D (u B:F):matrix f 4 u B=3*matrix f 3 u B:=
      Refract.scale (k:=1) (t:=2) (G.good.restrict u).lip (G.tint.down G.good.lip u) B
    norm_num only [Nat.reducePow,Nat.reduceAdd] at X
    have :=D (i+1) (A+r)
    have :=D (i-1) (A-r)
    omega
  have :=charges f A 4 I J K
  have :=U 1 one_ne_zero
  have :=U (-1) (by decide)
  omega

theorem few (G:Cup 3 3 3 7 z f)
    (S:Solid 3 3 ((f ∘ put i) ∘ put o) A) (I:i≠l) (J:i≠h) (K:l≠h)
    (R:r≠0) (W:∀x<3^5,f x=A → load 5 4 r z x≤26):
    matrix f 4 l A<27 ∨ matrix f 4 h A<27:=by
  by_contra! L
  have D:63≤matrix f 4 i A:=mass63 (G.down i) S
  have :=beside G S I J K
  have T:=force (m:=4) G.good.lip (agree_digit G.tint A) I J K W
    (by omega) (by omega) (by omega) (by omega)
  exact internal (G.down i) S R T (less G.good.lip W (by decide) i)

end Torus.Pencil.Arbor.Depth.BranchRay.Gate
