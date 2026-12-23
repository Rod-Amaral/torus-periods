import TorusFiveArborLandingStrong
namespace Torus.Pencil.Arbor.Depth.Landing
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
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Groups
variable {I J L P R₀ S U₀ V W Y:ZMod 3}
open Torus.Chain.Canopy.Last
variable {u₀ v₀ c₀ t₀ b₀ p₀:ℤ}
variable {E₀:F→F}
variable {I₀ J₀ L₀:ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {v₁:ℕ→ℤ}
variable {α β κ ι:F}
open Torus.Pencil.Arbor.Depth.BranchRay
variable {C₀ C₁:F}
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open Torus.Pencil.Arbor.Depth.Jetty
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Shoal

theorem draw (H:Feasible 3 4 12 z) (T:Tint 3 4 3 z f)
    (R:r≠0) (L:l≠i) (Y:y<3^3) (B₁:A-f (put l y)=r*(i-l)):
    Cover (child z i) (f ∘ put i) A r:=by
  intro x X C j J U S V
  have Z:U.image (put i)⊆range (3^4):=by
    intro w E
    obtain ⟨v,Y₀,rfl⟩:=mem_image.mp E
    exact mem_range.mpr (put_lt i (mem_range.mp (S Y₀)))
  have F₁:∀w∈U.image (put i),(3:ℤ)^(j+1)∣(w:ℤ)-put i x ∧
      matchAt 3 3 (j+1) r ((w:ℤ)-put i x) (z w-z (put i x)):=by
    intro w E
    obtain ⟨v,Y₀,rfl⟩:=mem_image.mp E
    exact transfer H.lip i (V v Y₀)
  rw [←card_image_of_injective U (put_injective i),
    show 3-(j+1)=4-(j+1+1) by omega]
  obtain ⟨E,A₁⟩:=Sector.aim T X Y (I:=i) (L:=l) C rfl B₁ L
  exact projection H.free (put_lt l Y) E R A₁ (by omega) (by omega) Z F₁

theorem single_view (G:Layer 3 3 6 z f) (W:Orchard.Mixed 3 f) (i A:F):
    Port (child z i) (f ∘ put i) A (A+1):=by
  have J:=G.down W i
  refine ⟨J.good,J.tint,by simp,J.room A,?_⟩
  obtain ⟨l,L,y,Y,K⟩:=W.away i A
  let r:=(A-f (put l y))/(i-l)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr K.symm) (sub_ne_zero.mpr L.symm)
  exact ⟨r,R,draw G.good G.tint R L Y (div_mul_cancel₀ _ (sub_ne_zero.mpr L.symm)).symm⟩

theorem double_view (G:Layer 3 3 6 z f) (Q:busy (matrix f 3) i A):
    Both (child z i) (f ∘ put i) A:=by
  refine ⟨?_,?_,?_⟩
  · intro r R
    obtain ⟨l,L,y,Y,E⟩:=Pillar.access Q r R
    exact draw G.good G.tint R L Y E
  · intro r R x X C
    have V:=Peak.limit G.good G.tint R (i:=i) X C
    have K:=Peak.positive (M:=matrix f 3) (i:=i) (A:=A) Q R
    norm_num only [Nat.reducePow,Nat.reduceAdd] at V ⊢
    omega
  intro r R x X C
  obtain ⟨l,L,y,Y,E⟩:=Pillar.access Q r R
  obtain ⟨K,P⟩:=Sector.aim G.tint (I:=i) (L:=l) X Y C rfl E L
  obtain ⟨q,_,U,F₁⟩:=Sector.extend K P (by decide:0<4)
  exact ⟨q,U,anchor_limit G.good (put_lt l Y) K (by rw [U];exact R) F₁⟩

end Torus.Pencil.Arbor.Depth.Landing
