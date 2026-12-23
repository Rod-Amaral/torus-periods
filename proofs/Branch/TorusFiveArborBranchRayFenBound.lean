import TorusFiveArborBranchRayFenPath
namespace Torus.Pencil.Arbor.Depth.BranchRay.Fen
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


theorem Window.uniform (G:Window z f) (Q:groupSize 3 4 f A=54):False:=by
  obtain ⟨i,W⟩:=Fen.choose G.grid.tips Q
  have P:groupSize 3 3 (f ∘ put i) A=18:=G.grid.tips.level Q i
  have U:=G.grid.down i
  obtain ⟨l,H,x,X,C,K⟩:=G.settle W P
  have V:matrix (f ∘ put i) 3 l A=18:=by
    unfold matrix
    rw [(U.down l).full]
    have R:groupSize 3 2 ((f ∘ put i) ∘ put l) A=6:=U.tips.level P l
    rw [R]
    decide
  obtain ⟨B,Y⟩:=stripe_whole (d:=3) U.good.lip (i:=l)
    (fun _ X C _ Z E=>(pow_dvd_pow _ (show 3≤4 by decide)).trans (H _ X C _ Z E)) (by omega)
  have D:=stripe_eq Y X C
  have T:=Rime.ray_tail U.good.lip (agree_digit U.tint A) X C D 3
  have L:=Rime.ray_total 3 (f ∘ put i) (tint 3 3 (child z i)) A l B
  have M:=Rime.screen_three (G.screen W one_ne_zero) l B
  have N:=Rime.screen_three (G.screen W (by decide:(2:F)≠0)) l B
  rw [as_bin,V] at Y
  have F₁:=Groups.price_step G.grid.good.lip (agree_digit G.grid.tint A) (i:=i) (put_lt l X) C 3
  have Z:=G.budget.three (put_lt i (put_lt l X))
  rw [G.grid.full,U.full,Q,P] at F₁
  rw [V,U.full,P] at L
  dsimp only [localz] at K
  norm_num only [Nat.reducePow,Nat.reduceAdd,Nat.reduceMul] at *
  omega

theorem Window.bound (G:Window z f) (i A:F):matrix f 3 i A<18:=by
  by_contra! R
  have K:matrix f 3 i A=18:=le_antisymm ((G.grid.tips.down i).bound _) R
  rcases lt_or_eq_of_le (G.grid.tips.bound A) with L|L
  · exact G.alert K L
  exact G.uniform L

theorem less729 (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (Q:¬ConstantClass 6 4 f) (i l A:F):
    groupSize 3 4 ((f ∘ put i) ∘ put l) A≤51:=by
  have G:Plane 1 4 14 z f:=⟨H,T,Q⟩
  have V:=(window G i).bound l A
  unfold matrix at V
  rw [((G.down i).down l).full]
  norm_num;omega

end Torus.Pencil.Arbor.Depth.BranchRay.Fen
