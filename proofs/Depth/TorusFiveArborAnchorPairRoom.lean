import TorusFiveArborAnchorPairHit
import TorusFiveArborGroupThree
namespace Torus.Pencil.Arbor.Depth.AnchorPair
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a d b x y k n t m j q r e : ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l h ρ σ A B : F}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section
variable {c s t₀ r₀ e₀ L R C D G V W X Y Z : F}
open Torus.Chain.Canopy Torus.Chain.Canopy.Last
open Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Arbor.Depth.Orders
variable {α β γ ξ η δ : F}

variable {u v w : Place}

theorem Across.apart (J:Across u v j s) : u≠v := by
  rintro rfl
  rcases J with Q|Q|Q <;>simp at Q

theorem spareAt (H:Feasible 3 6 14 z) (J:Across u v j s) (M:j+d=3)
    (P:Tie z u v 3) (A:Fixed z u 4) (B:Fixed z v 4) (V:v.tone z ≠ u.tone z) :
    Room 3 2 d (u.below z) := by
  let r:F:=(v.tone z-u.tone z)/s
  have N:r≠0:=div_ne_zero (sub_ne_zero.mpr V) J.ne
  have R:v.atD z (j+d)-u.atD z (j+d)=r*s := by
    rw [M]
    exact (div_mul_cancel₀ _ J.ne).symm
  refine ⟨r,N,?_⟩
  intro x X₀
  have C:= (two (rate z d r u x) J.apart).trans (limit H u X₀ N d)
  rw [inner H, pay J (by rw [M];exact P) A B (by omega) (by omega) X₀ R] at C
  have E:0<3^j:=by positivity
  norm_num only [Nat.reducePow] at C ⊢
  omega

theorem Pair.spareZero (T:Pair z i l) (U:u.row=i) : Room 3 2 0 (u.below z) := by
  refine ⟨1,one_ne_zero,?_⟩
  intro x P
  have E:=T.quiet _ (put_lt u.part (put_lt u.tile P)) 1 (mem_units.mpr one_ne_zero)
  rw [load_step (Lip.sub T.H.lip _),load_step (Lip.sub (Lip.sub T.H.lip _) _)] at E
  unfold Place.below
  rw [U]
  have V₀:load 3 0 (1:F) (child (child (child z i) u.part) u.tile) x=0:=by
    have A₀:=(mul_eq_zero.mp (Nat.add_eq_zero_iff.mp E).2).resolve_left (by decide)
    exact (mul_eq_zero.mp (Nat.add_eq_zero_iff.mp A₀).2).resolve_left (by decide)
  rw [V₀]
  decide

end

end Torus.Pencil.Arbor.Depth.AnchorPair
