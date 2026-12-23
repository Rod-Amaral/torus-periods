import TorusFiveArborBranchRayFenPockets
namespace Torus.Pencil.Arbor.Depth.BranchRay.Fen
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


theorem gather_mass (H:Lip 3 z)
    (P:PartialPrefix 3 3 4 (localz z l h) (localf f l h) A)
    (K:a≤groupSize 3 3 (localf f l h) A)
    (X:x<3^3) (C:f (put l (put h x))=A):Mass 3 4 z (put l (put h x)) a:=by
  let R:=(range (3^3)).filter fun y=>localf f l h y=A
  refine ⟨R.image (put l ∘ put h),?_,?_,?_⟩
  · intro w E
    obtain ⟨y,Y,rfl⟩:=mem_image.mp E
    exact mem_range.mpr (put_lt l (put_lt h (mem_range.mp (mem_filter.mp Y).1)))
  · rw [card_image_of_injective _ ((put_injective l).comp (put_injective h))]
    exact K
  intro w E
  obtain ⟨y,Y,rfl⟩:=mem_image.mp E
  simp only [Function.comp_apply]
  constructor
  · rw [dx,dx,pow_two,←mul_assoc]
    exact dvd_mul_right _ _
  rw [dy H,dy (Lip.sub H l),show 4+2=4+1+1 by rfl,pow_succ',pow_succ' _ 4]
  exact mul_dvd_mul_left _ (mul_dvd_mul_left _ (P x X C _ (mem_range.mp (mem_filter.mp Y).1)
    (mem_filter.mp Y).2))

theorem peer (H:Lip 3 z)
    (P:PartialPrefix 3 4 5 (child z l) (f ∘ put l) A)
    (K:18≤matrix (f ∘ put l) 3 h A):
    ∃y<3^3,f (put l (put h y))=A ∧ Mass 3 4 z (put l (put h y)) 18:=by
  have E:0<groupSize 3 3 (localf f l h) A:=lt_of_lt_of_le (by decide) K
  obtain ⟨y,Y⟩:=card_pos.mp E
  obtain ⟨Y,V⟩:=mem_filter.mp Y
  have F₁:=mem_range.mp Y
  exact ⟨y,F₁,V,gather_mass H (Fern.descend (Lip.sub H l) P h) K F₁ V⟩

theorem concord (H:Lip 3 z) (T:Tint 3 5 3 z f) (G:Rich 5 3 5 z f A)
    (P:PartialPrefix 3 4 5 (child z l) (f ∘ put l) A)
    (K:18≤matrix (f ∘ put l) 3 h A) (L:18≤matrix (f ∘ put l) 3 h' A) (N:h≠h')
    (I:l≠i) (X:x<3^4) (C:f (put i x)=A) (E:Mass 3 4 z (put i x) 12)
    (Y:y<3^4) (D:f (put l y)=A):
    (3:ℤ)^5∣z (put l y)-z (put i x):=by
  obtain ⟨u,U,O,V⟩:=peer H P K
  obtain ⟨v,W,Q,J⟩:=peer H P L
  have Z (t:ℕ) (T:t<3^4) (R:f (put l t)=A):
      (3:ℤ)^6∣z (put l t)-z (put l (put h u)):=by
    rw [dy H,show 6=5+1 by rfl,pow_succ']
    exact mul_dvd_mul_left _ (P _ (put_lt h U) O _ T R)
  have B:(3:ℤ)^5∣z (put l y)-z (put l (put h u)):=(pow_dvd_pow _ (show 5≤6 by decide)).trans
    (Z y Y D)
  by_contra A₁
  have B₁:¬(3:ℤ)^5∣z (put l (put h u))-z (put i x):=fun R=>A₁
    (by simpa only [sub_add_sub_cancel] using dvd_add B R)
  obtain ⟨r,R,M⟩:=Halves.slope (agree_digit T A) I X (put_lt h U) C O B₁
  apply incompatible G (by decide:3<4) (by decide) (put_lt i X) C R _ _ _
    (Z _ (put_lt h' W) Q) E V J (by decide) M
  · exact (exact_edge I _ _).2
  · rw [dx];exact dvd_mul_right _ _
  rw [dx,pow_two,Nat.cast_ofNat,Int.mul_dvd_mul_iff_left (by decide:(3:ℤ)≠0)]
  exact (exact_edge N.symm _ _).2

end Torus.Pencil.Arbor.Depth.BranchRay.Fen
