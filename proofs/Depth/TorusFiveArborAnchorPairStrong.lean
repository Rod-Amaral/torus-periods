import TorusFiveArborAnchorPairField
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

theorem enough (H:Feasible 3 6 14 z) (S:Silent 3 2 4 ((Place.mk i h α).below z)) :
    Keel.strong z i h α := by
  let u:=Place.mk i h α
  obtain ⟨_,f,_,B₀,D₀⟩:=S.strip (by decide) (u.graph H)
  intro x P I y Q J k K
  obtain ⟨i₀,x',P',rfl⟩:=breakdown (show x<3^(3+1) from P)
  obtain ⟨j₀,y',Q',rfl⟩:=breakdown (show y<3^(3+1) from Q)
  rw [put_cast] at I J
  subst i₀ j₀
  change (3:ℤ)^(6+k)∣z (u.atX y')-z (u.atX x')
  rw [u.expand H.lip,D₀ _ P' _ Q']
  cases k with
  | zero=>
    rw [←mul_assoc]
    exact dvd_mul_of_dvd_left (by decide) _
  | succ k=>
    rw [dx,pow_succ'] at K
    have V : (3:ℤ)^k∣f y'-f x':=B₀.lip (Int.dvd_of_mul_dvd_mul_left (by decide:(3:ℤ)≠0) K)
    rw [show 6+k.succ=3+(4+k) by omega,pow_add _ 3,pow_add _ 4]
    exact mul_dvd_mul_left _ (mul_dvd_mul_left _ V)

theorem Flank.apart (T:Flank z i l) (U:varying z i h) (N:α≠β) :
    ¬Tie z ⟨i,h,α⟩ ⟨i,h,β⟩ 6 :=
  Keel.separate T.H N (enough T.H (T.silent U α)) (enough T.H (T.silent U β))
    (put_lt α (by decide:0<3^3)) (put_cast _ _) (put_lt β (by decide:0<3^3)) (put_cast _ _)

theorem Flank.full (T:Flank z i l) (U:varying z i h) (α:F) :
    Filled 3 2 4 0 ((Place.mk i h α).below z) 0 :=
  (T.silent U α).filled (by decide) (Place.graph _ T.H)
    ((show ∀k:ℕ,k=7→11≤k+4 by intro k K;omega) _ Trio.three_cost) (by decide)

end

end Torus.Pencil.Arbor.Depth.AnchorPair
