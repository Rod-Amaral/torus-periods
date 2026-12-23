import TorusFiveArborSpillAlign
namespace Torus.Pencil.Arbor.Depth.Spill
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Fuse Torus.Pencil.Fuse.Wing Torus.Pencil.Fuse.Arbor
variable {x y d a b t n j k s : ℕ} {z : ℕ→ℤ} {C:Policy 3}
local notation "F" => ZMod 3
variable {i l r h u o : ZMod 3}
open Torus.Pencil.Fuse.Envelope
variable {f:ℕ→ZMod 3} {v w m:ZMod 3}
open Torus.Pencil.Fuse.Arbor.BranchRay
variable {M:Map'} {q e A B p P Q X Y:ℕ}
variable {S:F→Fin 24}
open Torus.Pencil.Arbor.Depth.Globe
open Torus.Pencil.Arbor.Depth.BranchRay.Early
variable {m₀:ℕ}
variable {p₀:ℕ} [Fact p₀.Prime] {ρ σ:ZMod p₀} {I O:ℤ}
variable {g:ℕ→ZMod 3}
open Torus.Pencil.Arbor.Depth.Lens Torus.Pencil.Arbor.Depth.Canopy
open Torus.Pencil.Arbor.Depth.Sector
open Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Arbor.Depth.Wave
variable {c e₀ j₀ t₀ r₀:ZMod 3} {α β:F→F}
open Torus.Pencil.Arbor.Depth.Stream

structure ExceptionAt (z:ℕ→ℤ) (i o u:F):Prop where
  fixed:∀l t:F,(l,t)≠(i,o)→Trio.color z l t=u
  change:Trio.color z i o≠u

theorem ExceptionAt.smooth (T:ExceptionAt z i o u) (N:l≠i):
    ¬Active (root 3 (child z l)):=by
  rintro ⟨j,k,R⟩
  exact R ((T.fixed l j (by simp [N])).trans (T.fixed l k (by simp [N])).symm)

theorem ExceptionAt.vary (T:ExceptionAt z i o u):Active (root 3 (child z i)):=by
  refine ⟨o,o+1,fun W=>T.change (W.trans ?_)⟩
  exact T.fixed _ _ (by simp)

theorem ExceptionAt.clear (T:ExceptionAt z i o u) (L:Lip 3 z)
    (P₁:¬Active (root 3 z)) (N:j₀≠o):
    Clean a z i j₀:=by
  intro r R x
  rw [scale_cross L P₁]
  suffices cross 1 1 r z i j₀.val=0 by rw [this,zero_mul]
  apply sum_eq_zero
  intro l _
  rw [sum_digits 3 0]
  apply sum_eq_zero
  intro t _
  rw [pow_zero,sum_range_one,put_zero]
  apply ite_eq_right
  rintro ⟨K,E⟩
  have B:Trio.color z l t-r*l=Trio.color z i j₀-r*i:=(second_match L P₁ _ _ _ _ _).mp E
  rw [T.fixed _ _ (by simp [K]),T.fixed _ _ (by simp [N])] at B
  exact K (mul_left_cancel₀ R (sub_right_inj.mp B))

theorem ExceptionAt.small (T:ExceptionAt z i o u) (H:Feasible 3 (a+2) n z)
    (P₁:¬Active (root 3 z)) (N:l≠i):
    ∃r:F,r≠0 ∧ Loose a (child z l) r:=by
  let r:=(Trio.color z i o-u)/(i-l)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr T.change) (sub_ne_zero.mpr N.symm)
  refine ⟨r,R,?_⟩
  intro x X
  obtain ⟨j,x,Y,rfl⟩:=breakdown X
  apply forbid_level (H.raise_height (Nat.le_add_right n 2)) P₁ R _ x Y
  intro Z
  apply no_match N.symm (Trio.val_lt o) Z
  apply (second_match H.lip P₁ _ _ _ _ _).mpr
  change Trio.color z i o-r*i=Trio.color z l j-r*l
  rw [T.fixed l j (by simp [N])]
  have K:r*(i-l)=Trio.color z i o-u:=div_mul_cancel₀ _ (sub_ne_zero.mpr N.symm)
  linear_combination -K

end Torus.Pencil.Arbor.Depth.Spill
