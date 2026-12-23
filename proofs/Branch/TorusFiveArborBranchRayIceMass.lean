import TorusFiveArborBranchRayIceVeil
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


theorem Rows.other_mass (R:Fern.Rows a z f L) (H:Feasible 3 (a+2) n z)
    (T:Tint 3 (a+2) (a+1) z f)
    (O:A≠B) (J:A≠C) (K:B≠C) (D:(merge L).win C=0)
    (X:(L h).win A=3^a) (I:h≠i) (U:h≠l) (V:i≠l):
    2*3^a≤matrix f (a+1) i A+matrix f (a+1) l A:=by
  by_cases W:0<(L i).seen C
  · have E:=(R.limits H T).rules.equal U I V.symm O J K D W
    have :=R.uniform (i:=l) (A:=A) (E.symm.trans X)
    unfold matrix
    omega
  by_cases W₁:0<(L l).seen C
  · have E:=(R.limits H T).rules.equal I U V O J K D W₁
    have :=R.uniform (i:=i) (A:=A) (E.symm.trans X)
    unfold matrix
    omega
  have P₁:=((R.limits H T).parts O J K D i).2
  have P₂:=((R.limits H T).parts O J K D l).2
  unfold matrix
  rw [(R i).model.count,(R l).model.count]
  omega

theorem measure (R:Fern.Rows a z f L) (H:Feasible 3 (a+2) n z)
    (T:Tint 3 (a+2) (a+1) z f)
    (O:A≠B) (J:A≠C) (K:B≠C) (D:(merge L).win C=0)
    (X:groupSize 3 (a+1) (f ∘ put h) A=2*3^a):
    4*3^a≤groupSize 3 (a+2) f A:=by
  have W:(L h).win A=3^a:=by
    rw [(R h).model.count] at X
    have :=(R h).most A
    have :=(R h).model.scale.room A
    omega
  have P:=Rows.other_mass R H T O J K D W (i:=h+1) (l:=h-1)
    (by simp) (Ne.symm (by simp)) ((show ∀h:F,h+1≠h-1 by decide) _)
  rw [row_sum (i:=h) (a+1) f A zero_ne_one]
  unfold matrix at *
  omega

theorem above (R:Fern.Rows a z f L) (H:Feasible 3 (a+2) n z)
    (T:Tint 3 (a+2) (a+1) z f) (Q:0<(merge L).win A):
    3^(a+1)<groupSize 3 (a+2) f A:=by
  rw [(Quorum.Model.join (fun i=>(R i).model) (R.limits H T).rules).count,pow_succ']
  exact (R.limits H T).dense A Q

end Torus.Pencil.Arbor.Depth.BranchRay.Ice
