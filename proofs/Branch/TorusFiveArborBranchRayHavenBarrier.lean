import TorusFiveArborBranchRayHavenLower
namespace Torus.Pencil.Arbor.Depth.BranchRay.Haven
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
open Torus.Pencil.Arbor.Depth.BranchRay.Gulf
open Torus.Pencil.Arbor.Depth.BranchRay.Glade
open Torus.Pencil.Arbor.Depth.BranchRay.Grotto
variable {δ:ℕ}
open Torus.Pencil.Arbor.Depth.BranchRay.Gale
open Torus.Pencil.Arbor.Depth.BranchRay.Guyot
open Torus.Pencil.Arbor.Depth.Reciprocal
open Torus.Pencil.Arbor.Depth.BranchRay.Harbor

theorem quiet (H:Feasible 3 3 11 z) (P:Prefix 3 3 4 z)
    (R:r≠0) (Y:∀x<3^3,load 3 2 r z x≤8) (Q:∀x<3^3,need 3 4 3 z x≤63):False:=by
  let f:ℕ→F:=fun _=>0
  have E:Solid 3 3 f 0:=fun _ _=>rfl
  have G:Gain 3 3 z f 0:=by
    refine ⟨fun _ X _ _ V _=>(pow_dvd_pow _ (by decide:3≤4)).trans (P _ X _ V),fun i=>?_⟩
    have D:=P.down H.lip i
    refine ⟨fun _ X _ _ V _=>D _ X _ V,fun l=>?_⟩
    have V:=H.restrict i
    apply gain_of_silent (V.restrict l)
    apply prefixSilent (V.restrict l) (D.down V.lip l) R
    intro x X
    have K:=Y _ (put_lt i (put_lt l X))
    rw [load_step H.lip,load_step V.lip] at K
    norm_num only [Nat.reduceAdd]
    omega
  obtain ⟨x,X,_,U⟩:=Reserve.start (k:=2) (b:=4) (D:=3) H G E
  have :=Q _ X
  norm_num [Reserve.penalty] at U
  omega

theorem barrier (H:Feasible 3 3 11 z) (P:Prefix 3 3 3 z)
    (Q:FlatView 3 3 3 q 2 z) (R:(q:F)≠0)
    (S:∀i:F,∃v:ℕ,(v:F)≠0 ∧ FlatView 3 2 2 v 2 (child z i))
    (Y:∃r:F,r≠0 ∧ ∀x<3^3,load 3 2 r z x≤8)
    (J:∀x<3^3,need 3 4 3 z x≤63) (L:∀x<3^3,need 3 3 4 z x≤32):False:=by
  obtain ⟨f,T⟩:=P.tint
  obtain ⟨r,N,W⟩:=Y
  apply lower H T Q R S _ L
  intro A U
  exact Haven.quiet H (fun x X y Y=>(T.diff X Y).mp ((U x X).trans (U y Y).symm)) N W J

theorem image (H:Feasible 3 (m+2) n z) (T:Tint 3 (m+2) d z f)
    (S:Solid 3 m ((f ∘ put i) ∘ put o) A) (P:Prefix 3 m d (localz z i o))
    (I:i≠l) (U:A≠B) (W:0<matrix f (m+1) l B) (L:2≤m):
    ∃q:ℕ,(q:F)≠0 ∧ FlatView 3 m d q 2 (localz z i o):=by
  let r:=(A-B)/(i-l)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr U) (sub_ne_zero.mpr I)
  have K:A-B=r*(i-l):=(div_mul_cancel₀ _ (sub_ne_zero.mpr I)).symm
  have C:0<3^m:=by positivity
  obtain ⟨y,Y,B₁⟩:=Wave.present_iff.mpr W
  have X:=put_lt o C
  obtain ⟨E,F₁⟩:=aim T X Y (I:=i) (L:=l) (S _ C) B₁ K I.symm
  obtain ⟨q,_,V,F₂⟩:=Sector.extend E F₁ (by omega:0<m+2)
  exact ⟨q,V.trans_ne R,local_view H P (put_lt l Y) E (V.trans_ne R) C L F₂⟩
end Torus.Pencil.Arbor.Depth.BranchRay.Haven
