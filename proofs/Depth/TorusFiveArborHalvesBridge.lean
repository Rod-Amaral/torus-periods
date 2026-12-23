import TorusFiveArborWeftPeaks
import TorusFiveArborHalvesAlternating
namespace Torus.Pencil.Arbor.Depth.Halves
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

open Torus.Pencil.Stagger

theorem code_pattern (t:ℕ):Alternating (t+1) t (code t):=by
  intro x X y Y
  constructor
  · intro P
    by_contra V
    have E:Exact 2 0 ((y:ℤ)-x):=by
      rw [Exact,pow_zero,pow_one]
      exact ⟨one_dvd _,by omega⟩
    have H:=code_exact X Y (by omega:0<2*(t+1)) E
    rw [mul_zero,add_zero] at H
    exact H.2 P
  intro V
  have E:(2:ℤ)^(0+1)∣(y:ℤ)-x:=by rw [pow_one];omega
  have K:=closer X Y E
  rw [mul_zero,add_zero] at K
  exact (pow_dvd_pow _ (by omega)).trans K

theorem no_shortening (H:Feasible 3 (t+1) (2*(t+1)+c) z) (L:0<c)
    (M:∀x<3^(t+1), (3:ℤ)^(t+1)∣z x-code t x):
    t≤2*c:=by
  have R (x y:ℕ) (X:x<3^(t+1)) (Y:y<3^(t+1)):
      (3:ℤ)^(t+1)∣(z y-z x)-(code t y-code t x):=by
    rw [sub_sub_sub_comm]
    exact dvd_sub (M _ Y) (M _ X)
  apply alternating_height H L
  · intro x X y Y
    have K:=dvd_add ((pow_dvd_pow _ (Nat.le_succ t)).trans (R x y X Y)) (common t x y)
    rwa [sub_add_cancel] at K
  intro x X y Y
  rw [←code_pattern t x X y Y]
  constructor
  · intro V
    have E:=dvd_sub V (R x y X Y)
    rwa [sub_sub_cancel] at E
  intro V
  have E:=dvd_add (R x y X Y) V
  rwa [sub_add_cancel] at E
end Torus.Pencil.Arbor.Depth.Halves
