import TorusFiveArborBranchRayIceTwin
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


theorem electoral (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (R:Fern.Rows 4 z f L) (O:A≠B) (J:A≠C) (K:B≠C) (D:(merge L).win C=0)
    (U:0<(merge L).win A) (i:F):0<(L i).win A:=by
  have E (l:F):(L l).win A=(L i).win A:=by
    by_cases I:l=i
    · rw [I]
    obtain ⟨h,Q,W⟩:=Torus.Pencil.Trio.other I
    apply (R.limits H T).rules.equal I W.symm Q.symm O J K D
    have :=Pillar.tricolor243 H T h C
    rw [(R h).model.count,absent_row D] at this
    omega
  change 0<∑l:F,(L l).win A at U
  rw [sum3,E 0,E 1,E 2] at U
  omega

theorem terminal (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (R:Fern.Rows 4 z f L) (O:A≠B) (J:A≠C) (K:B≠C) (D:(merge L).win C=0)
    (U:0<(merge L).win A) (V:0<(merge L).win B):Fit 5 6 z f A:=by
  apply Fit.join H.lip
  intro i
  have X:=electoral H T R O J K D U i
  have Y:=electoral H T R O.symm K J D V i
  have E:=(R.limits H T).parts O J K D i
  exact ((R i).fit A (by omega)).raise
    (fun _ R₀ _ X₁ E₀=>(R.limits H T).load (fun l=>(R l).model) H T O X V R₀ X₁ E₀)

theorem top (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f) (Q:OpenTips 5 f)
    (R:Fern.Rows 4 z f L) (O:A≠B) (J:A≠C) (K:B≠C) (D:(merge L).win C=0)
    (U:0<(merge L).win A) (V:0<(merge L).win B):Two 5 z f A B C:=
  ⟨H,T,Q,O,J,K,⟨_,Quorum.Model.join (fun i=>(R i).model) (R.limits H T).rules,D,U,V⟩,
   (by intro d P S;omega),terminal H T R O J K D U V,
   (by intro d P S;omega),terminal H T R O.symm K J D V U⟩

theorem Two.row (G:Two 5 z f A B C) (i:F):Two 4 (child z i) (f ∘ put i) A B C:=by
  obtain ⟨L,R⟩:=ready243.rows G.good G.color G.openTips
  obtain ⟨D,U,V⟩:=G.votes R
  exact G.descend R (electoral G.good G.color R G.ne G.left G.right D U i)
    (electoral G.good G.color R G.ne.symm G.right G.left D V i)

end Torus.Pencil.Arbor.Depth.BranchRay.Ice
