import TorusFiveArborBranchRayPureOrbit
namespace Torus.Pencil.Arbor.Depth.BranchRay.Pure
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

theorem lone_diff (i:F) (e:F→F) (h o:F):
    let v:ℤ:=(put h (e h).val:ℤ)-put o (e o).val
    (lone i e h:ℤ)-lone i e o=3*v ∧ (v:F)=h-o:=by
  simp only [lone,pos,dx,Int.cast_sub,Int.cast_natCast,put_cast]
  exact ⟨rfl,trivial⟩

theorem strike (G:Node 2 z f A B) (S:Solid 3 2 (f ∘ put i) A) (D:Shape z i U₀ V E₀)
    (J:U₀≠V) (N:l≠i) (X:x<9) (C:f (put l x)=B) (R:r≠0):
    ∃o h:F,h≠o ∧ matchAt 3 3 1 r ((lone i E₀ h:ℤ)-lone i E₀ o)
      (z (lone i E₀ h)-z (lone i E₀ o)):=by
  by_contra! L
  let g:F→F:=fun j=>tint 3 4 z (lone i E₀ j)
  have P (h o:F) (E:h≠o):g h-g o≠r*(h-o):=by
    intro W
    apply L o h E
    obtain ⟨K,Y⟩:=lone_diff i E₀ h o
    rw [←Y] at W
    exact tint_match (balance D G S h o) K W
  have K:∀h o r u v:F,h≠0 → o≠0 → h≠o → r≠0 → u≠r*h → v≠r*o → u-v≠r*(h-o) →
      u+v=0:=by decide +kernel
  apply bias G S D J N X C
  intro h o H O T
  have V₁:=K h o r (g h-g 0) (g o-g 0) H O T R (by simpa using P h 0 H)
    (by simpa using P o 0 O) (by rw [sub_sub_sub_cancel_right];exact P h o T)
  obtain ⟨u,F₁,U⟩:=tint_diff (p:=3) (m:=4) (balance D G S h 0)
  obtain ⟨v,F₂,V₂⟩:=tint_diff (p:=3) (m:=4) (balance D G S o 0)
  have F₃:(3:ℤ)∣u+v:=by
    rw [←show ((3:ℕ):ℤ)=3 by rfl,←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_add,U,V₂]
    exact V₁
  rw [F₁,F₂,←mul_add]
  exact mul_dvd_mul_left ((↑(3:ℕ):ℤ)^4) F₃

theorem strike_cost (G:Node 2 z f A B) (S:Solid 3 2 (f ∘ put i) A)
    (D:Shape z i U₀ V E₀) (J:U₀≠V) (N:l≠i) (X:x<9) (C:f (put l x)=B) (R:r≠0):
    ∃v<3^2,tint 3 3 z (put i v)=V ∧ 1≤load 2 3 r (child z i) v:=by
  obtain ⟨o,h,L,W⟩:=strike G S D J N X C R
  rw [lone,lone,pos,pos,matchAt,dx,dy G.good.lip,show 1+1+3=0+1+3+1 by decide,
    pow_succ' _ (0+1+3),mul_left_comm ((↑(3:ℕ):ℤ)^3*r.val) (↑(3:ℕ):ℤ)] at W
  have P:Exact 3 0 ((put h (E₀ h).val:ℤ)-put o (E₀ o).val):=by
    refine ⟨by simp,?_⟩
    rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
    simpa [put_cast,eq_comm] using L
  refine ⟨_,put_lt o (E₀ o).val_lt,D.alone o,?_⟩
  exact point_cost (by decide:0<2) (put_lt h (E₀ h).val_lt) P
    (Int.ModEq.mul_left_cancel' (by decide:(↑(3:ℕ):ℤ)≠0) W)
end Torus.Pencil.Arbor.Depth.BranchRay.Pure
