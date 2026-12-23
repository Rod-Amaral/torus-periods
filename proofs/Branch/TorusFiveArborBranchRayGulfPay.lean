import TorusFiveArborBranchRayGulfRaise
namespace Torus.Pencil.Arbor.Depth.BranchRay.Gulf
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

theorem pay54 (G:Curtain 2 12 4 z f)
    (Q:groupSize 3 4 f A=54) (M:Roomy 4 3 26 z f A)
    (W:∀r:F,r≠0→Ray 4 3 z f A r):
    ∃x<3^4,f x=A ∧ 162≤need 4 3 4 z x:=by
  have E:groupSize 3 3 f A=18:=by
    rw [G.grid.full] at Q
    norm_num only [Nat.reducePow,Nat.reduceAdd] at Q
    omega
  obtain ⟨l,H,x,X,C,K⟩:=settle G E M
  have V:matrix f 3 l A=18:=by
    unfold matrix
    rw [(G.grid.down l).full]
    have R:groupSize 3 2 (f ∘ put l) A=6:=G.grid.tips.level E l
    rw [R]
    decide
  obtain ⟨B,Y⟩:=stripe_whole (d:=3) G.grid.good.lip (i:=l)
    (fun _ X C _ Z E=>(pow_dvd_pow _ (show 3≤4 by decide)).trans (H _ X C _ Z E)) (by omega)
  have D:=stripe_eq Y X C
  have P:=agree_digit G.grid.tint A
  have T:=Rime.ray_tail G.grid.good.lip P X C D 3
  have L:=Rime.ray_total 3 f (tint 3 3 z) A l B
  have S:=Rime.screen_three ((W 1 one_ne_zero).screen P) l B
  have N:=Rime.screen_three ((W 2 (by decide)).screen P) l B
  rw [as_bin,V] at Y
  rw [V,Q] at L
  have Z:=put_lt l X
  norm_num only [Nat.reducePow,Nat.reduceAdd] at *
  exact ⟨_,Z,C,by omega⟩

theorem Basin5.mixed (G:Basin5 z f i o A) (Q:matrix f 4 h A=54):
    Orchard.Mixed 3 (f ∘ put h):=by
  intro l B S
  have U:=Foray.same G.grid (by decide) G.core S
  subst B
  have :=heavy G.grid S G.small
  omega

theorem Basin5.plane (G:Basin5 z f i o A) (Q:matrix f 4 h A=54):
    Plane 1 2 12 (child z h) (f ∘ put h):=by
  have K:=G.grid.down h
  have E:Ferry.Stage (child z h) (f ∘ put h):=⟨K.good,K.tint,K.budget⟩
  have W:=G.mixed Q
  refine ⟨K.good,K.tint,?_⟩
  intro D
  obtain ⟨l,D⟩:=slice_down D
  obtain ⟨t,x,X,Y⟩:=slice_down D
  have S:Spot (f ∘ put h) l (f (put h (put l (put t x)))):=⟨t,fun y Z=>Y _ Z (by simp)⟩
  have Q₁:groupSize 3 4 (f ∘ put h) A=54:=Q
  rw [matrix_sum,sumcol] at Q₁
  have :=E.all18 W 0 A
  have :=E.all18 W 1 A
  have :=E.all18 W 2 A
  have L:matrix (f ∘ put h) 3 l A=18:=by
    rcases Torus.Pencil.Trio.cases3 l with rfl|rfl|rfl <;>omega
  obtain ⟨B,_,V⟩:=E.lead W S
  by_cases U:A=B
  · subst B;omega
  obtain ⟨C,F₁,F₂⟩:=Torus.Pencil.Trio.other U
  have :=Ferry.total (f ∘ put h) 3 l U F₂.symm F₁.symm
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Gulf
