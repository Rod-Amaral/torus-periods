import TorusFiveArborSectorLift
namespace Torus.Pencil.Arbor.Depth.Sector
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

variable {ρ:ZMod p} {w:ℕ}

omit [Fact p.Prime] in
theorem shorten {X Z:ℤ} (H:fits p m d t X Z) (J:j+1≤m):
    fits p (j+1) d t X Z:=
  Int.ModEq.of_dvd (pow_dvd_pow _ (Nat.add_le_add_right J d)) H

theorem exterior (E:Exact p 0 ((x:ℤ)-w))
    (H:matchAt p d 0 ρ ((x:ℤ)-w) (z x-z w)) (J:j<m)
    (Q:0<j) (V:(p:ℤ)^j∣(y:ℤ)-x)
    (L:matchAt p d j ρ ((y:ℤ)-x) (z y-z x)):
    ∃u<p^m,(u:ZMod p)=ρ ∧ partner p m d u z w y ∧
        fits p (j+1) d u ((x:ℤ)-w) (z x-z w):=by
  have B:Exact p 0 ((y:ℤ)-w):=by
    refine ⟨by simp,fun R=>E.2 ?_⟩
    have I:=dvd_sub R ((pow_dvd_pow _ Q).trans V)
    rwa [sub_sub_sub_cancel_left] at I
  have K:matchAt p d 0 ρ ((y:ℤ)-w) (z y-z w):=by
    have T:matchAt p d 0 ρ ((y:ℤ)-x) (z y-z x):=
      Int.ModEq.of_dvd (pow_dvd_pow _ (by omega:0+1+d≤j+1+d)) L
    unfold matchAt at *
    simpa only [←mul_add,sub_add_sub_cancel] using Int.ModEq.add T H
  obtain ⟨u,M,U,F₁⟩:=extend B K (Nat.zero_lt_of_lt J)
  refine ⟨u,M,U,⟨by rintro rfl;exact B.2 (by simp),F₁⟩,?_⟩
  have I:=Int.ModEq.sub (shorten F₁ J) (adjust V L U)
  simpa only [fits,←mul_sub,sub_sub_sub_cancel_left] using I
end Torus.Pencil.Arbor.Depth.Sector
