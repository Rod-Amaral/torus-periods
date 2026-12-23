import TorusFiveArborAnchorPairLoad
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

def Fixed (z:ℕ→ℤ) (u:Place) (k:ℕ) : Prop :=
  ∀ x<27,(3:ℤ)^k∣z (u.atX x)-z (u.atX 0)

theorem Pair.base (T:Pair z i l) (U:u.row=i) : Fixed z u 4 := by
  intro x P
  have K:(3:ℤ)^2 ∣ (put u.part (put u.tile x):ℤ)-put u.part (put u.tile 0) := by
    rw [dx,dx]
    exact ⟨(x:ℤ)-0,by simp;ring⟩
  have Q:=T.quiet.deep (Lip.sub T.H.lip i)
    (put_lt u.part (put_lt u.tile (by decide:0<3^3)))
    (put_lt u.part (put_lt u.tile (show x<3^3 from P))) K
  unfold Place.atX
  rw [U,dy T.H.lip,show 4=3+1 by decide,pow_succ' _ 3]
  exact mul_dvd_mul_left _ Q

theorem fixedMore (H:Feasible 3 6 14 z) (S:Silent 3 2 4 (u.below z)) : Fixed z u 7 := by
  obtain ⟨_,g₀,_,_,D⟩:=S.strip (by decide) (u.graph H)
  intro x P
  rw [u.expand H.lip,D 0 (by decide) x P]
  exact ⟨g₀ x-g₀ 0,by rw [show 7=3+4 by decide,pow_add _ 3,mul_assoc];rfl⟩

theorem labelEq (M:(3:ℤ)^(k+1)∣z y-z x) :
    tint 3 k z y=tint 3 k z x := by
  obtain ⟨a,E,L⟩:=tint_diff (p:=3) (z:=z) ((pow_dvd_pow _ (Nat.le_succ k)).trans M)
  rw [E,pow_succ] at M
  have J:(3:ℤ)∣a:=Int.dvd_of_mul_dvd_mul_left (by positivity:(3:ℤ)^k≠0) M
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mpr J] at L
  exact sub_eq_zero.mp L.symm

theorem Fixed.digit (P:Fixed z u k) (U:x<27) (L:d<k) :
    tint 3 d z (u.atX x)=u.atD z d := labelEq ((pow_dvd_pow _ L).trans (P _ U))

end

end Torus.Pencil.Arbor.Depth.AnchorPair
