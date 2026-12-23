import TorusFiveArborBranchRayFerryScope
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

theorem Stage.fixed (G:Stage z f) (X:x<3^3) (D:f (put i x)=A) (I:i≠l)
    (E:B-A=r*(l-i)) (P:0<matrix f 3 l B) (U:#(scope z f (put i x) l B r)≤1):
    ∃q:ℕ,(q:F)=r ∧ ∀y<3^3,f (put l y)=B→Chord.Near 2 2 q z (put i x) (put l y):=by
  have K (y:ℕ) (Y:y<3^3) (F₁:f (put l y)=B):
      ∃q∈scope z f (put i x) l B r,(q:F)=r ∧ Chord.Near 2 2 q z (put i x) (put l y):=by
    obtain ⟨N,M⟩:=Sector.aim G.tint Y X F₁ D E I
    obtain ⟨q,Q,L,R⟩:=Sector.extend N M (by decide:0<2)
    exact ⟨q,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr Q,L⟩,y,Y,F₁,R⟩,L,R⟩
  unfold matrix groupSize at P
  obtain ⟨y,Y⟩:=card_pos.mp P
  obtain ⟨Y,C⟩:=mem_filter.mp Y
  obtain ⟨q,Q,L,_⟩:=K y (mem_range.mp Y) C
  refine ⟨q,L,fun w W B₁=>?_⟩
  obtain ⟨v,V,_,J⟩:=K w W B₁
  rw [card_le_one.mp U q Q v V]
  exact J

theorem Stage.ceiling (G:Stage z f) (X:x<3^3) (I:i≠l) (R:(q:F)≠0)
    (D:∀y<3^3,f (put l y)=B→Chord.Near 2 2 q z (put i x) (put l y)):
    matrix f 3 l B≤9:=by
  unfold matrix groupSize
  rw [←card_image_of_injective _ (put_injective l)]
  apply Refract.volume (d:=2) (j:=2) (by decide) (by decide) G.good (put_lt i X) R
  intro w W
  obtain ⟨y,Y,rfl⟩:=mem_image.mp W
  obtain ⟨Y,C⟩:=mem_filter.mp Y
  exact ⟨put_lt _ (mem_range.mp Y),Chord.exact_edge I.symm _ _,D _ (mem_range.mp Y) C⟩

theorem Stage.unit (G:Stage z f) (R:(q:F)=r)
    (D:∀y<3^3,f (put l y)=B→Chord.Near 2 2 q z (put i x) (put l y))
    (O:o≠h) (Y:y<3^2) (C:f (put l (put o y))=B):
    matrix (f ∘ put l) 2 h B ≤load 3 2 r (child z l) (put o y):=by
  let V:=((range (3^2)).filter (fun w=>f (put l (put h w))=B)).image (put h)
  have L:#V=matrix (f ∘ put l) 2 h B:=by
    rw [show V=_ from rfl,card_image_of_injective _ (put_injective h)]
    rfl
  have K:V ⊆ range (3^3):=by
    intro w W
    obtain ⟨w,W₁,rfl⟩:=mem_image.mp W
    exact mem_range.mpr (put_lt _ (mem_range.mp (mem_filter.mp W₁).1))
  rw [←L]
  calc
    _ = ∑_∈V,1:=by simp
    _ ≤ ∑w∈V,wt 3 2 r ((w:ℤ)-put o y) (child z l w-child z l (put o y)):=by
      apply sum_le_sum
      intro w W
      obtain ⟨w,W₁,rfl⟩:=mem_image.mp W
      obtain ⟨X,J⟩:=mem_filter.mp W₁
      have P:=(D _ (put_lt _ Y) C).flip.follow (D _ (put_lt _ (mem_range.mp X)) J)
      have V₁:=Reciprocal.occupied (h:=2) (a:=4) (p:=3) (d:=2) (z:=z)
        (x:=put l (put o y)) (y:=put l (put h w)) P R (by
          rw [dx,pow_succ',mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)≠0)]
          exact (Chord.exact_edge O.symm _ _).2) (by decide)
      rw [dx,dy G.good.lip,wt_step] at V₁
      omega
    _ ≤ _:=sum_le_sum_of_subset K

end Torus.Pencil.Arbor.Depth.BranchRay.Ferry
