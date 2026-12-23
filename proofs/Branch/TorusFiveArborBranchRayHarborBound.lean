import TorusFiveArborBranchRayHarborTwo
namespace Torus.Pencil.Arbor.Depth.BranchRay.Harbor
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

theorem lock (G:Cup 3 3 3 7 z f)
    (P:PartialPrefix 3 5 5 z f A) (S:Solid 3 3 ((f ∘ put i) ∘ put o) A):
    Prefix 3 3 3 (localz z i o):=by
  intro x X y Y
  have E:=P _ (put_lt i (put_lt o X)) (S _ X) _ (put_lt i (put_lt o Y)) (S _ Y)
  rw [dy G.good.lip,dy (Lip.sub G.good.lip i),←mul_assoc,←pow_two,
      show 5=2+3 from rfl,pow_add] at E
  exact (mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)^2≠0)).mp E

theorem impossible (G:Cup 3 3 3 7 z f) (C:Prefix 3 3 4 (localz z i o))
    (R:r≠0) (V:∀x<3^3,load 3 3 r (localz z i o) x≤5):False:=by
  let g:ℕ→F:=fun _=>0
  have H:Feasible 3 3 11 (localz z i o):=(G.good.restrict i).restrict o
  have F₁ (u:F):Silent 3 1 4 (child (localz z i o) u):=by
    have M:=C.down H.lip u
    apply prefixSilent (H.restrict u) M R
    apply M.gap (H.restrict u).lip
    intro x X
    have K:=V _ (put_lt u X)
    rw [load_step H.lip] at K
    norm_num only [Nat.reducePow,Nat.reduceAdd] at K ⊢
    omega
  have X₁:Solid 3 3 g 0:=fun _ _=>rfl
  have Y:Gain 3 3 (localz z i o) g 0:=by
    refine ⟨fun x X _ y Y _=>(pow_dvd_pow _ (by decide:3≤4)).trans (C x X y Y),fun u=>?_⟩
    exact gain_of_silent (H.restrict u) (fun x X d K=>F₁ u x X d (by omega))
  obtain ⟨x,X,_,W⟩:=Reserve.start (k:=2) (b:=4) (D:=3) H Y X₁
  have :=(G.down i).budget.three (put_lt o X)
  have :=Forge.ignore_cross (Lip.sub G.good.lip i) 3 x 4 3 o
  norm_num only [Reserve.penalty,ite_true,ite_false,Nat.reduceAdd,Nat.reducePow,localz] at *
  omega

theorem bound (G:Cup 3 3 3 7 z f)
    (P:PartialPrefix 3 5 5 z f A) (S:Solid 3 3 ((f ∘ put i) ∘ put o) A)
    (I:i≠l) (U:A≠B):matrix f 4 l B≤27:=by
  by_contra! L
  let r:=(A-B)/(i-l)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr U) (sub_ne_zero.mpr I)
  have K:A-B=r*(i-l):=(div_mul_cancel₀ _ (sub_ne_zero.mpr I)).symm
  have D:=lock G P S
  obtain ⟨q,q',Q,Q',N,W,W'⟩:=two G.good G.tint S D I K R L (by decide)
  have V (x:ℕ) (X:x<3^3):load 3 3 r (localz z i o) x≤5:=by
    have M:=Peak.limit G.good G.tint R (i:=i) (A:=A) (put_lt o X) (S _ X)
    obtain ⟨h,J,N⟩:=Torus.Pencil.Trio.other I
    rw [rays_ext _ I N.symm J.symm,show A+r*(l-i)=B by linear_combination K,load_step (Lip.sub G.good.lip i)] at M
    norm_num only [Nat.reducePow,Nat.reduceAdd,localz] at M ⊢
    omega
  have H:Feasible 3 3 11 (localz z i o):=(G.good.restrict i).restrict o
  apply impossible G _ R V
  obtain ⟨g,T⟩:=D.tint
  exact Harbor.clear H T R W W' Q Q' N V
end Torus.Pencil.Arbor.Depth.BranchRay.Harbor
