import TorusFiveArborAnchorPairSingle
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

theorem Pair.repeatAt (T:Pair z i l) (h:F) : ∃A:F, twice z i h A := by
  let f:=label z i h
  by_contra! R₀
  have I : Function.Injective f := by
    intro x y E
    by_contra N
    exact R₀ (f x) ⟨x,y,N,rfl,E.symm⟩
  have N:f 1-f 0≠0:=sub_ne_zero.mpr (I.ne one_ne_zero)
  have E:f 2-f 0=(f 1-f 0)*2:=
    (show ∀A B C:F,B≠A→C≠A→C≠B→C-A=(B-A)*2 by decide) _ _ _ (I.ne one_ne_zero)
      (I.ne (by decide)) (I.ne (by decide))
  let u:=Place.mk i h 0
  let v:=Place.mk i h 1
  let w:=Place.mk i h 2
  have P (t:F) (J:t≠0) (B:f t-f 0=(f 1-f 0)*t) :
      rate z 1 (f 1-f 0) u 0 ⟨i,h,t⟩ = 243 := by
    exact pay (z:=z) (u:=u) (v:=⟨i,h,t⟩) (x:=0) (d:=1) (a:=4) (b:=4) (ρ:=f 1-f 0) (j:=2) (s:=t) (Or.inr (Or.inr ⟨rfl,(sub_zero _).symm,J,rfl,rfl⟩))
      (T.within rfl rfl (by decide) (by decide)) (T.base rfl) (T.base rfl)
      (by decide) (by decide) (by decide) B
  have Z₀:= (two (rate z 1 (f 1-f 0) u 0)
    (show v≠w from fun W=> (by decide:(1:F)≠2) (congrArg Place.tile W))).trans
      (limit T.H u (by decide) N 1)
  change rate z 1 (f 1-f 0) u 0 ⟨i,h,1⟩ +
      rate z 1 (f 1-f 0) u 0 ⟨i,h,2⟩ ≤ 243 at Z₀
  rw [P 1 one_ne_zero (mul_one _).symm,P 2 (by decide) E] at Z₀
  omega

end

end Torus.Pencil.Arbor.Depth.AnchorPair
