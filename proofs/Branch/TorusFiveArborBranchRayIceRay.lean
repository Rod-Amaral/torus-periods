import TorusFiveArborBranchRayFloeClose
import TorusFiveArborPillarConclusion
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


def Ray (m d:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A r:F):Prop:=
  ∀x<3^m,f x=A→∀j:ℕ,j<m→∀U:Finset ℕ,U⊆range (3^m)→
    (∀y∈U,(3:ℤ)^j∣(y:ℤ)-x ∧ matchAt 3 d j r ((y:ℤ)-x) (z y-z x))→U.card≤3^(m-(j+1))

theorem Ray.pre (H:Lip 3 z) (i:F) (S:U⊆range (3^m))
    (V:∀y∈U,(3:ℤ)^j∣(y:ℤ)-x ∧ matchAt 3 d j r ((y:ℤ)-x) (child z i y-child z i x)):
    U.image (put i)⊆range (3^(m+1)) ∧ ∀w∈U.image (put i),(3:ℤ)^(j+1)∣(w:ℤ)-put i x ∧
      matchAt 3 d (j+1) r ((w:ℤ)-put i x) (z w-z (put i x)):=by
  constructor
  · intro w E
    obtain ⟨y,Y,rfl⟩:=mem_image.mp E
    exact mem_range.mpr (put_lt i (mem_range.mp (S Y)))
  intro w E
  obtain ⟨y,Y,rfl⟩:=mem_image.mp E
  exact Sector.transfer H i (V y Y)

theorem Ray.down (M:Ray (m+1) d z f A r) (H:Lip 3 z) (i:F):
    Ray m d (child z i) (f ∘ put i) A r:=by
  intro x X C j J U S V
  obtain ⟨Y,L⟩:=Ray.pre H i S V
  rw [←card_image_of_injective U (put_injective i),show m-(j+1)=m+1-(j+1+1) by omega]
  exact M _ (put_lt i X) C (j+1) (by omega) _ Y L

theorem Ray.visible (K:0<m) (Q:OpenTips m f) (H:Feasible 3 (m+1) n z) (T:Tint 3 (m+1) d z f)
    (i A:F):∃r:F,r≠0 ∧ Ray m d (child z i) (f ∘ put i) A r:=by
  let l:=i+1
  have I:l≠i:=by simp [l]
  have V:∃x<3^m,f (put l x)≠A:=by
    by_contra! R
    apply Q
    have E:0<3^m:=by positivity
    refine ⟨put l 0,put_lt l E,?_⟩
    intro w W D
    obtain ⟨k,y,Y,rfl⟩:=breakdown W
    have M:k=l:=by
      exact same_put ((pow_dvd_pow _ (show 1≤m by omega)).trans D)
    subst k
    exact (R _ Y).trans (R _ E).symm
  obtain ⟨y,Y,C⟩:=V
  let r:=(A-f (put l y))/(i-l)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr C.symm) (sub_ne_zero.mpr I.symm)
  have E:A-f (put l y)=r*(i-l):=(div_mul_cancel₀ _ (sub_ne_zero.mpr I.symm)).symm
  refine ⟨r,R,?_⟩
  intro x X D j J U S W
  obtain ⟨L,P⟩:=Ray.pre H.lip i S W
  rw [←card_image_of_injective U (put_injective i),show m-(j+1)=m+1-(j+1+1) by omega]
  obtain ⟨M,Z⟩:=Sector.aim T X Y D rfl E I
  exact Sector.projection H.free (put_lt l Y) M R Z (by omega) (by omega) L P

end Torus.Pencil.Arbor.Depth.BranchRay.Ice
