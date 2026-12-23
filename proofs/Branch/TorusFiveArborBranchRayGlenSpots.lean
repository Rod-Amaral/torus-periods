import TorusFiveArborBranchRayGlenClear
namespace Torus.Pencil.Arbor.Depth.BranchRay.Glen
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

theorem spots (P:Pair81 z f i l h A B C) (W:matrix f 3 l A=18) (u:F):
    let k:=stripe 3 f (tint 3 3 z) A i u
    9∣k ∧ k<27:=by
  dsimp only
  rw [Foray.whole P.core]
  have E:=next_tint P.grid.good.lip P.grid.tint P.core
  have K:=sides (matrix f 3) P.il P.ih P.lh P.ab P.ac P.bc (by have:=P.left;omega) (by have:=P.right;omega)
  have D:=balance P.grid.good P.grid.tint P.core one_ne_zero E
    (Peak.positive K one_ne_zero) (Peak.positive K (by decide:(-1:F)≠0)) 0 u
  have :=Forge.by_three P.grid P.core P.il P.ab (all_lit P W) E 0 u
  norm_num only [Nat.reduceAdd] at D this
  constructor
  · omega
  by_contra! L
  have S:Solid 3 3 (tint 3 3 z ∘ put i) u:=Groups.enough L
  exact disperse P W (fun x X y Y=>(E.diff X Y).mp ((S x X).trans (S y Y).symm))

theorem test (D₁:9∣a₁ ∧ a₁<27) (D₂:9∣a₂ ∧ a₂<27) (D₃:9∣a₃ ∧ a₃<27)
    (J:a₁+a₂+a₃=27) (N:b₁=18 ∨ b₂=18 ∨ b₃=18) (U:18≤c₁+c₂+c₃)
    (L₁:Cap3 17 a₁ b₁ c₁) (L₂:Cap3 17 a₂ b₂ c₂) (L₃:Cap3 17 a₃ b₃ c₃):False:=by
  unfold Cap3 at *
  rcases N with N|N|N <;> omega

theorem eighteen (P:Pair81 z f i l h A B C) (W:matrix f 3 l A=18) (r:F)
    (U:∀x<3^4,f x=A→load 4 3 r z x≤17):False:=by
  let g:=tint 3 3 z
  have J:stripe 3 f g A i 0+stripe 3 f g A i 1+stripe 3 f g A i 2=27:=
    (stripe_sum 3 f g A i).trans (full_size P.core)
  have V:=Foray.limit P.grid.tint P.il P.ih P.lh U
  have D:18≤stripe 3 f g A h (0+r*(h-i))+stripe 3 f g A h (1+r*(h-i))+
      stripe 3 f g A h (2+r*(h-i)):=by
    rw [shifted_sum]
    exact (left_count P.swap 0).1
  apply test (spots P W 0) (spots P W 1) (spots P W 2) J _ D (V 0) (V 1) (V 2)
  obtain ⟨u,L⟩:=stripe_whole P.grid.good.lip (clear P W) (by rw [W];decide)
  rw [W] at L
  rcases Torus.Pencil.Trio.cases3 (u-r*(l-i)) with X|X|X <;>
    rw [←X,sub_add_cancel] <;> simp [L]

end Torus.Pencil.Arbor.Depth.BranchRay.Glen
