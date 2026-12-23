import TorusFiveArborBranchRayFenGain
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


theorem price81 (G:Curtain 2 12 4 z f)
    (Q:groupSize 3 3 f A=18) (W:Fit 2 4 z f A):
    ∃x<3^4,f x=A ∧ 180≤need 4 3 4 z x:=by
  have P:=G.gain (by decide) Q W
  have K:groupSize 3 4 f A=3^1*18:=by rw [G.grid.full,Q]
  obtain ⟨x,X,C,V⟩:=Reserve.bill (k:=0) (t:=3) (D:=4) (b:=3) G.grid.good P
    (Canopy.blocks G.grid.good.lip G.grid.tint A) K (by decide)
  rw [show PrimeBudget.cost 3 3 (18-1)=33 by decide] at V
  exact ⟨x,X,C,by norm_num [Reserve.penalty] at V;omega⟩

theorem price27 (G:Curtain 1 11 4 z f)
    (Q:groupSize 3 2 f A=6) (W:Fit 1 4 z f A):
    PartialPrefix 3 3 4 z f A ∧ ∃x<3^3,f x=A ∧ 48≤need 3 3 4 z x:=by
  have P:=G.gain (by decide) Q W
  have K:groupSize 3 3 f A=3^1*6:=by rw [G.grid.full,Q]
  obtain ⟨x,X,C,V⟩:=Reserve.bill (k:=0) (t:=2) (D:=4) (b:=3) G.grid.good P
    (Canopy.blocks G.grid.good.lip G.grid.tint A) K (by decide)
  rw [show PrimeBudget.cost 3 2 (6-1)=7 by decide] at V
  exact ⟨P.share,x,X,C,by norm_num [Reserve.penalty] at V;omega⟩

structure Window (z:ℕ→ℤ) (f:ℕ→F):Prop where
  grid:Plane 1 3 13 z f
  budget:Flow.Budget 3 4 3 4 7 z

theorem window (G:Plane 1 4 14 z f) (i:F):Window (child z i) (f ∘ put i):=by
  have V:Flow.Budget 3 5 2 5 7 z:=Flow.root_budget G.good rfl
  exact ⟨G.down i,V.down G.good (prefix_tint G.tint) i⟩

theorem Window.alert (G:Window z f) (Q:groupSize 3 3 (f ∘ put i) A=18)
    (W:groupSize 3 4 f A<54):False:=by
  obtain ⟨D,E⟩:=G.grid.island
  have P:D.win A<3^3:=by
    rw [E.model.count] at W
    have :=E.model.scale.small A
    norm_num at *
    omega
  choose L K using fun j:F=>(G.grid.down j).board
  have B:Fern.Rows 2 z f L:=K
  have V:=Firth.limits B (G.grid.beam (by decide)) G.grid.low
  have M:0<(merge L).win A:=by
    rw [(B i).model.count] at Q
    have Z:=(B i).model.scale.room A
    simp only [merge,Braid.row _ (show i≠i+1 by simp) (show i≠i-1 from Ne.symm (by simp))
      ((show ∀i:F,i+1≠i-1 by decide) i)]
    norm_num at Z
    omega
  have R:27<groupSize 3 4 f A:=by
    rw [(Quorum.Model.join (fun i=>(B i).model) V.rules).count]
    exact V.dense A M
  obtain ⟨x,X,C,H⟩:=price81 ((start G.grid).down i) Q (subfit G.grid.good.lip (E.fit A P) i)
  have U:=Groups.price_step G.grid.good.lip (agree_digit G.grid.tint A) (i:=i) X C 3
  rw [G.grid.full,(G.grid.down i).full,Q] at U
  have :=G.budget.three (put_lt i X)
  norm_num only [Nat.reducePow,Nat.reduceAdd] at U this
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Fen
