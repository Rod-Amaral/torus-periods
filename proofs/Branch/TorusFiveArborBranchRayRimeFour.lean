import TorusFiveArborBranchRayRimeNoEdges
namespace Torus.Pencil.Arbor.Depth.BranchRay.Rime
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

theorem separate (Q:OpenTips 2 f) (V:groupSize 3 3 f A=18) (O:A≠B)
    (X:x<3^3) (C:f x=B) (Y:y<3^3) (D:f y=B)
    (K:(3:ℤ)^2∣(y:ℤ)-x):x=y:=by
  obtain ⟨i,u,U,rfl⟩:=breakdown X
  obtain ⟨l,v,W,rfl⟩:=breakdown Y
  have W₀:=same_put K
  subst l
  obtain ⟨h,u₁,U₁,rfl⟩:=breakdown U
  obtain ⟨e,v₁,V₁,rfl⟩:=breakdown W
  have W₀:=same_put (one_less K)
  subst e
  have Z:=Q.spots V i O.symm h
  unfold matrix groupSize at Z
  have E:=card_le_one.mp Z _ (mem_filter.mpr ⟨mem_range.mpr U₁,C⟩)
    _ (mem_filter.mpr ⟨mem_range.mpr V₁,D⟩)
  rw [E]

theorem four (H:Feasible 3 4 n z) (T:Tint 3 4 3 z f)
    (I:i≠l) (R:r≠0) (E:B-A=r*(l-i))
    (G:Deviant (child z l) (f ∘ put l) A k) (O:A≠B)
    (L:∀w<3^3,f (put l w)=B→load 3 3 r (child z l) w≤1)
    (X:x<3^3) (C:f (put i x)=A):load 3 3 r (child z i) x≤5:=by
  have B₁:Reciprocal.Block 3 1 3 (put i) z (child z i):=
    (Reciprocal.Block.same 3 3 (child z i)).prepend H.lip
  let U:=(range (3^3)).filter fun y=>f (put l y)=B
  let S:=U.image (put l)
  have K:∀u∈S,u<3^(1+(2+1)):=by
    intro w W
    obtain ⟨u,Y,rfl⟩:=mem_image.mp W
    exact put_lt _ (mem_range.mp (mem_filter.mp Y).1)
  have D:∀u∈S,Exact 3 0 ((u:ℤ)-put i x) ∧ matchAt 3 3 0 r ((u:ℤ)-put i x) (z u-z (put i x)):=by
    intro w W
    obtain ⟨u,Y,rfl⟩:=mem_image.mp W
    obtain ⟨Y₁,C₁⟩:=mem_filter.mp Y
    exact Sector.aim T (mem_range.mp Y₁) X C₁ C E I
  have P:=Reciprocal.trade (a:=2) H.free B₁ (by decide) R X K D (by
    intro w W v V _
    obtain ⟨u,Y,rfl⟩:=mem_image.mp W
    obtain ⟨b,M,rfl⟩:=mem_image.mp V
    obtain ⟨Y₁,C₁⟩:=mem_filter.mp Y
    obtain ⟨M₁,C₂⟩:=mem_filter.mp M
    rw [dx,dy H.lip,wt_step,no_edges G O L (mem_range.mp Y₁) C₁ (mem_range.mp M₁) C₂,mul_zero])
  have Y:4≤Reciprocal.coverage 3 3 S:=by
    rw [Reciprocal.coverage,show S=U.image (put l) from rfl,image_image,card_image_of_injOn]
    · exact G.minority O
    intro u W v V N
    have B₂:(↑(3:ℕ):ℤ)^3∣(put l v:ℤ)-put l u:=by
      rw [←Int.modEq_iff_dvd,←Nat.cast_pow,Int.natCast_modEq_iff]
      exact N
    obtain ⟨Y₁,C₁⟩:=mem_filter.mp W
    obtain ⟨M₁,C₂⟩:=mem_filter.mp V
    exact separate G.openTips G.full O (mem_range.mp Y₁) C₁ (mem_range.mp M₁) C₂ (one_less B₂)
  norm_num only [Nat.reducePow,Nat.reduceAdd] at P
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Rime
