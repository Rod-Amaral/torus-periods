import TorusFiveArborBranchRayFerryStage
namespace Torus.Pencil.Arbor.Depth.BranchRay.Ferry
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

theorem Stage.center (G:Stage z f)
    (Q:busy (matrix f 3) i A) (S:Solid 3 2 ((f ∘ put i) ∘ put l) A)
    (V:¬Solid 3 3 (f ∘ put i) A):PartialPrefix 3 3 3 (child z i) (f ∘ put i) A:=by
  have P:=agree_digit (G.tint.down G.good.lip i) A
  have U:=Flood.first G.good G.tint Q S V
  have D:PartialPrefix 3 2 2 (child (child z i) l) ((f ∘ put i) ∘ put l) A:=
    fun x X _ y Y _=>U x X y Y
  apply Peak.gather (G.good.restrict i).lip P D
  · rw [full_size S];decide
  rw [full_size S]
  exact fun _ R _ X C=>G.margin Q R X C

theorem Stage.price (G:Stage z f)
    (Q:busy (matrix f 3) i A) (S:Solid 3 2 ((f ∘ put i) ∘ put l) A)
    (V:¬Solid 3 3 (f ∘ put i) A):
    3*matrix f 3 i A+matrix f 3 (i+1) A+matrix f 3 (i-1) A≤63:=by
  have H:=G.good.restrict i
  have U:=G.gain Q S V
  obtain ⟨x,X,E,F₁⟩:=Reserve.start (k:=1) (b:=4) (D:=3) (H.restrict l) U S
  have W:=Groups.price_step H.lip (G.center Q S V) (i:=l) X E 4
  have L:=Groups.price_step G.good.lip (agree_digit G.tint A) (i:=i) (put_lt l X) E 4
  have O:=G.budget.three (put_lt i (put_lt l X))
  rw [full_size S] at W
  rw [row_sum (i:=i) 3 f A zero_ne_one] at L
  unfold matrix
  norm_num only [Reserve.penalty,ite_true,ite_false,Nat.reduceAdd,Nat.reducePow,localz] at *
  omega

theorem Stage.triple (G:Stage z f) (i A:F):
    matrix f 3 i A=3*matrix f 2 i A:=
  Refract.scale (k:=1) (t:=1) (G.good.restrict i).lip (G.tint.down G.good.lip i) A

theorem Stage.heavy (G:Stage z f) (U:18<matrix f 3 i A):
    21≤matrix f 3 i A ∧ ∃l:F,Solid 3 2 ((f ∘ put i) ∘ put l) A:=by
  constructor
  · have :=G.triple i A;omega
  obtain ⟨l,L,_⟩:=Canopy.fullest 2 (f ∘ put i) A
  refine ⟨l,Groups.enough ?_⟩
  have K:=Refract.scale (k:=1) (t:=0) ((G.good.restrict i).restrict l).lip
    ((G.tint.down G.good.lip i).down (G.good.restrict i).lip l) A
  unfold matrix at *
  norm_num only [Nat.reducePow,Nat.reduceAdd] at *
  omega

theorem Stage.adjacent (G:Stage z f) (W:Orchard.Mixed 3 f) (R:r≠0)
    (Q:Matrix.rays (matrix f 3) i A r=0):
    matrix f 3 i A≤matrix f 3 (i+1) A ∧ matrix f 3 i A≤matrix f 3 (i-1) A ∧
    0<matrix f 3 (i+1) (A-r) ∧ 0<matrix f 3 (i-1) (A+r):=by
  unfold Matrix.rays at Q
  have E:=Landing.exc W (i+1) A R
  have F₁:=Landing.exc W (i-1) A R
  have X:0<matrix f 3 (i+1) (A-r):=by omega
  have Y:0<matrix f 3 (i-1) (A+r):=by omega
  have Z:=Matrix.rays_bound G.good G.tint X (neg_ne_zero.mpr R)
  have Z':=Matrix.rays_bound G.good G.tint Y (neg_ne_zero.mpr R)
  rw [Matrix.rays,(show ∀i:F,i+1+1=i-1 by decide) i,
    (show ∀a r:F,a-r+ -r=a+r by decide) A r,add_sub_cancel_right,
    sub_neg_eq_add,sub_add_cancel] at Z
  rw [Matrix.rays,sub_add_cancel,←sub_eq_add_neg,add_sub_cancel_right,
    (show ∀i:F,i-1-1=i+1 by decide) i,
    (show ∀a r:F,a+r- -r=a-r by decide) A r] at Z'
  have P:=Landing.whole f (i+1) A R
  have L:=Landing.whole f (i-1) A R
  norm_num only [Nat.reducePow] at Z Z'
  exact ⟨by omega,by omega,X,Y⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Ferry
