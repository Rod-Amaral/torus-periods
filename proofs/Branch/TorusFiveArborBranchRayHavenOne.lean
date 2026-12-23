import TorusFiveArborBranchRayHavenBarrier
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

theorem mass (P:Harbor.Panel z f A B C) (i:F):72≤matrix f 4 i A:=by
  have :=P.sum i
  have :=P.nine i
  omega

theorem rich (P:Harbor.Panel z f A B C):216≤groupSize 3 5 f A:=by
  rw [matrix_sum,sumcol]
  have :=mass P 0
  have :=mass P 1
  have :=mass P 2
  omega

theorem core (P:Harbor.Panel z f A B C) (i:F):
    ∃o:F,Solid 3 3 ((f ∘ put i) ∘ put o) A:=by
  by_contra! L
  have K:Orchard.Mixed 3 (f ∘ put i):=by
    intro o U Q
    obtain ⟨l,h,S⟩:=P.core
    have :=Foray.same P.grid (by decide) S Q
    subst U
    exact L o Q
  have W:=mass P i
  unfold matrix at W
  rw [matrix_sum,sumcol] at W
  have :=(P.stage i).all18 K 0 A
  have :=(P.stage i).all18 K 1 A
  have :=(P.stage i).all18 K 2 A
  omega

theorem cost (P:Harbor.Panel z f A B C)
    (S:Solid 3 3 ((f ∘ put i) ∘ put o) A) (X:x<3^3):
    need 3 4 3 (localz z i o) x≤63 ∧ need 3 3 4 (localz z i o) x≤32:=by
  have H:=P.grid.good
  have W:=P.grid.budget.three (put_lt i (put_lt o X))
  have V:=(P.grid.down i).budget.three (put_lt o X)
  have D:=Groups.price_step H.lip (agree_digit P.grid.tint A) (i:=i) (put_lt o X) (S _ X) 3
  have E:=Groups.price_step (Lip.sub H.lip i) (down H.lip P.lock i) (i:=o) X (S _ X) 3
  have Z:=Forge.ignore_cross (Lip.sub H.lip i) 3 x 4 3 o
  have N:=full_size S
  have :=rich P
  have :=mass P i
  unfold matrix at *
  norm_num only [Nat.reducePow,Nat.reduceAdd,localz] at *
  omega

theorem one (P:Harbor.Panel z f A B C) (I:i≠l) (V:0<matrix f 4 i B)
    (W:0<matrix f 4 l B):False:=by
  obtain ⟨o,S⟩:=core P i
  obtain ⟨x,X,D⟩:=Wave.present_iff.mpr V
  obtain ⟨h,y,Y,rfl⟩:=breakdown X
  have J:o≠h:=by
    intro L
    subst h
    exact P.ab ((S _ Y).symm.trans D)
  have L:=Harbor.lock P.grid P.lock S
  have G:=P.grid.down i
  obtain ⟨q,R,Q⟩:=Haven.image P.grid.good P.grid.tint S L I P.ab W (by decide)
  have H:Feasible 3 3 11 (localz z i o):=G.good.restrict o
  have K:0<matrix (f ∘ put i) 3 h B:=Wave.present_iff.mp ⟨y,Y,D⟩
  apply barrier H L Q R _ _ (fun x X=>(cost P S X).1) (fun x X=>(cost P S X).2)
  · intro j
    have S₀:Solid 3 2 (((f ∘ put i) ∘ put o) ∘ put j) A:=fun _ X=>S _ (put_lt j X)
    exact Haven.image G.good G.tint S₀ (L.down H.lip j) J P.ab K (by decide)
  let r:=(B-A)/(h-o)
  have R₀:r≠0:=div_ne_zero (sub_ne_zero.mpr P.ab.symm) (sub_ne_zero.mpr J.symm)
  refine ⟨r,R₀,fun u U=>?_⟩
  have M:=Peak.limit G.good G.tint R₀ (i:=o) (A:=A) U (S _ U)
  obtain ⟨v,N,T⟩:=Torus.Pencil.Trio.other J
  rw [rays_ext _ J T.symm N.symm,show A+r*(h-o)=B by
    rw [show r*(h-o)=B-A by exact div_mul_cancel₀ _ (sub_ne_zero.mpr J.symm),add_sub_cancel]] at M
  norm_num only [Nat.reducePow,Nat.reduceAdd,localz] at M ⊢
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Haven
