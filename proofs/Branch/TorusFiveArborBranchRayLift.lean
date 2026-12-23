import TorusFiveArborSectorHeight
namespace Torus.Pencil.Arbor.Depth.BranchRay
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

variable {X Z:ℤ} {ρ:ZMod p}

omit [Fact p.Prime] in
theorem trim (H:fits p m d q X Z) (J:s≤m):fits p s d q X Z:=
  Int.ModEq.of_dvd (pow_dvd_pow _ (Nat.add_le_add_right J d)) H

omit [Fact p.Prime] in
theorem change_slope (V:(p:ℤ)^j∣X) (H:fits p (j+s) d q X Z)
    (L:(p:ℤ)^s∣(u:ℤ)-q):fits p (j+s) d u X Z:=by
  apply Int.ModEq.trans H
  rw [Int.modEq_iff_dvd,←sub_mul,←mul_sub,add_comm (j+s) d,add_comm j s,pow_add,pow_add,
    mul_assoc]
  exact mul_dvd_mul_left _ (mul_dvd_mul L V)

theorem one_digit (L:(q:ZMod p)=ρ) (K:fits p 1 d q X Z):matchAt p d 0 ρ X Z:=by
  have C:(p:ℤ)^1∣(ρ.val:ℤ)-q:=by
    rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
    simp [L]
  exact change_slope (j:=0) (by simp) K C

theorem at_anchor (E:Exact p 0 ((x:ℤ)-w))
    (H:fits p m d q ((x:ℤ)-w) (z x-z w)) (J:j+s≤m) (Q:0<j)
    (K:0<s) (V:(p:ℤ)^j∣(y:ℤ)-x)
    (L:fits p (j+s) d q ((y:ℤ)-x) (z y-z x)):
    ∃u<p^m,(u:ZMod p)=q ∧ partner p m d u z w y ∧
        fits p (j+s) d u ((x:ℤ)-w) (z x-z w):=by
  have B:Exact p 0 ((y:ℤ)-w):=by
    refine ⟨by simp,fun R=>E.2 ?_⟩
    have I:=dvd_sub R ((pow_dvd_pow _ Q).trans V)
    rwa [sub_sub_sub_cancel_left] at I
  have F₁:fits p (j+s) d q ((y:ℤ)-w) (z y-z w):=by
    simpa only [fits,←mul_add,sub_add_sub_cancel] using Int.ModEq.add L (trim H J)
  obtain ⟨u,M,U,F₂⟩:=extend B (one_digit rfl (trim F₁ (by omega))) (by omega:0<m)
  have A₁:=(pow_dvd_pow _ (show s≤j+s by omega)).trans (precise B F₁ (trim F₂ J))
  refine ⟨u,M,U,⟨by rintro rfl;exact B.2 (by simp),F₂⟩,?_⟩
  have I:=Int.ModEq.sub (trim F₂ J) (change_slope V L A₁)
  simpa only [fits,←mul_sub,sub_sub_sub_cancel_left] using I
end Torus.Pencil.Arbor.Depth.BranchRay
