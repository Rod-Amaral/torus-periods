import TorusFiveArborBranchRayGlassImage
namespace Torus.Pencil.Arbor.Depth.BranchRay.Glass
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

theorem stairs (H:Feasible 3 (a+2) n z) (T:Tint 3 (a+2) d z f)
    (S:Solid 3 (a+1) (f ∘ put i) A) (I:i≠l) (K:B-A=r*(l-i)) (R:r≠0)
    (P:0<matrix f (a+1) l B) (X:x<3^(a+1)) (E:Tint 3 (a+1) d (child z i) g) (j:F):
    ((Moment.slice r d (put i x) z (Reciprocal.row (a+1) i)).filter
      (fun y=>Moment.step 3 (put i x) y=j)).card=matrix g a ((x:F)+j) (g x+r*j):=by
  rw [slice_eq H T S I K R P X E,filter_image,card_image_of_injective _ (put_injective i),
    filter_filter]
  have V:((range (3^(a+1))).filter fun y:ℕ=>g y-g x=r*((y:F)-x) ∧
      Moment.step 3 (put i x) (put i y)=j)=
      ((range (3^a)).filter (fun w=>g (put ((x:F)+j) w)=g x+r*j)).image (put ((x:F)+j)):=by
    ext y
    rw [mem_filter,mem_image,step_put]
    constructor
    · rintro ⟨Y,L,D⟩
      obtain ⟨o,w,W,rfl⟩:=breakdown (mem_range.mp Y)
      rw [put_cast] at D
      have N:o=(x:F)+j:=by linear_combination D
      subst o
      rw [put_cast,add_sub_cancel_left] at L
      exact ⟨_,mem_filter.mpr ⟨mem_range.mpr W,by linear_combination L⟩,rfl⟩
    rintro ⟨w,W,rfl⟩
    obtain ⟨Y,D⟩:=mem_filter.mp W
    rw [put_cast,add_sub_cancel_left,D]
    exact ⟨mem_range.mpr (put_lt _ (mem_range.mp Y)),by ring,rfl⟩
  rw [V,card_image_of_injective _ (put_injective _)]
  rfl

theorem congruent (H:Feasible 3 (a+2) n z) (T:Tint 3 (a+2) d z f)
    (S:Solid 3 (a+1) (f ∘ put i) A) (I:i≠l) (K:B-A=r*(l-i)) (R:r≠0)
    (P:0<matrix f (a+1) l B) (E:Tint 3 (a+1) d (child z i) g)
    (D:1≤a) (Q:2≤Reciprocal.coverage 3 2 (Reciprocal.painted (a+1) l f B))
    (W:0<matrix g a o α):
    ((matrix g a (o+1) (α+r):ℕ):F)=matrix g a (o-1) (α-r):=by
  obtain ⟨t,Y,M⟩:=Wave.present_iff.mpr W
  let x:=put o t
  have X:x<3^(a+1):=put_lt o Y
  let V:=Moment.slice r d (put i x) z (Reciprocal.row (a+1) i)
  let w:=Moment.step 3 (put i x)
  have Z:put i x∈Reciprocal.row (a+1) i:=
    Reciprocal.row_mem.mpr ⟨put_lt i X,put_cast _ _⟩
  have L:∑y∈V,w y=0:=Moment.first H.free (Reciprocal.facing T S I K) R (by omega)
    Z (Sheaf.same_row (a+1) i _ Z) Q
  have U (j:F):∑y∈V with w y=j,w y=((matrix g a (o+j) (α+r*j):ℕ):F)*j:=by
    rw [sum_congr rfl (fun y Y=>show w y=j from (mem_filter.mp Y).2),sum_const,nsmul_eq_mul]
    unfold V w
    rw [stairs H T S I K R P X E,show g x=α from M,show (x:F)=o from put_cast _ _]
  rw [←sum_fiberwise V w w,show (univ:Finset F)={0,1,-1} by decide,
    sum_insert (by decide),sum_insert (by decide),sum_singleton,U,U,U] at L
  simp only [mul_zero,mul_one,mul_neg_one,zero_add,←sub_eq_add_neg,sub_eq_zero] at L
  exact L

end Torus.Pencil.Arbor.Depth.BranchRay.Glass
