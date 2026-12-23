import TorusFiveArborBranchRayIceMass
namespace Torus.Pencil.Arbor.Depth.BranchRay.Ice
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


structure Two (a:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A B C:F):Prop where
  good:Feasible 3 (a+1) (a+9) z
  color:Tint 3 (a+1) a z f
  openTips:OpenTips a f
  ne:A≠B
  left:A≠C
  right:B≠C
  wins:∃D:Quorum.Poll,Quorum.Model a f D ∧ D.win C=0 ∧ 0<D.win A ∧ 0<D.win B
  veil:Veil a 6 z f A
  fit:Fit a 6 z f A
  veil':Veil a 6 z f B
  fit':Fit a 6 z f B

theorem Two.swap (G:Two a z f A B C):Two a z f B A C:=by
  obtain ⟨_,M,D,U,V⟩:=G.wins
  exact ⟨G.good,G.color,G.openTips,G.ne.symm,G.right,G.left,
    ⟨_,M,D,V,U⟩,G.veil',G.fit',G.veil,G.fit⟩

theorem Two.votes (G:Two (a+1) z f A B C) (R:Fern.Rows a z f L):
    (merge L).win C=0 ∧ 0<(merge L).win A ∧ 0<(merge L).win B:=by
  obtain ⟨_,M,D,U,V⟩:=G.wins
  rw [win_model R G.good G.color M] at D U V
  exact ⟨D,U,V⟩

theorem Two.descend (G:Two (a+1) z f A B C) (R:Fern.Rows a z f L)
    (U:0<(L i).win A) (V:0<(L i).win B):Two a (child z i) (f ∘ put i) A B C:=
  ⟨G.good.restrict i,G.color.down G.good.lip i,G.openTips.down i,G.ne,G.left,G.right,
   ⟨_,(R i).model,absent_row (G.votes R).1 i,U,V⟩,
   G.veil.down G.openTips G.good G.color i,subfit G.good.lip G.fit i,
   G.veil'.down G.openTips G.good G.color i,subfit G.good.lip G.fit' i⟩

theorem Two.large (G:Two a z f A B C) (J:a≤4):3^a<groupSize 3 (a+1) f A:=by
  obtain ⟨_,M,_,U,_⟩:=G.wins
  obtain ⟨_,L⟩:=readiness J G.good G.color G.openTips
  rw [win_unique M L.model] at U
  rw [L.model.count]
  exact L.above A U

theorem Two.mixed (G:Two (a+1) z f A B C):Orchard.Mixed (a+1) f:=by
  intro i D₁ P
  apply G.openTips
  apply ConstantClass.up (i:=i)
  have E:0<3^(a+1):=by positivity
  exact ⟨0,E,fun _ X _=>(P _ X).trans (P _ E).symm⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Ice
