import TorusFiveArborAnchorPairFinal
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

open Torus.Pencil.Fuse.Arbor

theorem Pair.small (T:Pair z i l) : Feasible 3 5 12 (nextGraph 3 5 z i) :=
  T.H.compress i T.quiet

theorem Pair.reduce (T:Pair z i l) (P:x<3^5) (Q:y<3^5) :
    z (put i y)-z (put i x) =
     (3:ℤ)^2*(nextGraph 3 5 z i y-nextGraph 3 5 z i x) := by
  rw [dy T.H.lip,cut_diff (Lip.sub T.H.lip i) T.quiet P Q]
  unfold nextGraph
  norm_num
  ring

theorem Pair.first (T:Pair z i l) : ¬Active (root 3 (nextGraph 3 5 z i)) := by
  have P:=T.eq.nextGraph_prefix (b:=1) T.H.lip T.quiet
  rintro ⟨α,β,N⟩
  have E:=P _ (put_lt α (by decide:0<3^4)) _ (put_lt β (by decide:0<3^4))
  rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,residue T.small.lip,
    residue T.small.lip] at E
  exact N E

theorem Pair.constantPart (T:Pair z i l) (U:∀α β:F,label z i h α=label z i h β) :
    ¬Varies (nextGraph 3 5 z i) h := by
  rintro ⟨α,β,N⟩
  have P:Tie z ⟨i,h,α⟩ ⟨i,h,β⟩ 3:=T.within rfl rfl (by decide) (by decide)
  have V₀:=P.next (U β α)
  unfold Tie Place.atX at V₀
  dsimp only at V₀
  rw [T.reduce (put_lt h (put_lt α (by decide:0<3^3))) (put_lt h (put_lt β (by decide:0<3^3))),
      dy T.small.lip,←mul_assoc] at V₀
  have J:(3:ℤ)∣child (nextGraph 3 5 z i) h (put β 0)-child (nextGraph 3 5 z i) h (put α 0):=
    Int.dvd_of_mul_dvd_mul_left (by decide:(3:ℤ)^3≠0) V₀
  change ((3:ℕ):ℤ)∣_ at J
  rw [←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,residue (Lip.sub T.small.lip h),
    residue (Lip.sub T.small.lip h)] at J
  exact N J

end

end Torus.Pencil.Arbor.Depth.AnchorPair
