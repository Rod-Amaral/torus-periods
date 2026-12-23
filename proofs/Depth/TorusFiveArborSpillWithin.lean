import TorusFiveArborSpillCluster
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

def BoundThree (a b:ℕ) (z:ℕ→ℤ):Prop:=
  ∀x<3^(a+1),waste 3 (a+1) b z x≤3*3^a

theorem BoundThree.cheap (E:BoundThree a b z):Cheap a b z:=by
  intro x X
  have:=E _ X
  have H:0<3^a:=by positivity
  omega

theorem ExceptionAt.in_row (T:ExceptionAt z i o u)
    (H:Feasible 3 (a+5) (a+5+(b+1)) z) (P₁:¬Active (root 3 z))
    (Q:¬Quiet 3 (a+5) z) (E:Cheap (a+4) b z) (N:l≠i):
    Prefix 3 (a+4) (a+1) (child z l):=by
  obtain ⟨r,R,W⟩:=T.small H P₁ N
  have M:=E.modest.live H Q P₁ l
  rw [show a+5+(b+1)=a+4+(b+1)+1 by omega] at H
  exact (E.down H.lip l).prefix (H.restrict l) M (T.smooth N) R W

theorem ExceptionAt.in_cell (T:ExceptionAt z i o u)
    (H:Feasible 3 (a+5) (a+5+(b+1)) z) (E:BoundThree (a+4) b z) (N:j₀≠o):
    Prefix 3 (a+3) (a+2) (node z i j₀):=by
  obtain ⟨l,L,I⟩:=Trio.other N
  have A:root 3 (child z i) l=root 3 (child z i) j₀:=
    (T.fixed i l (by simp [L])).trans (T.fixed i j₀ (by simp [N])).symm
  have H₁:Feasible 3 (a+3) (a+3+(b+1)) (node z i j₀):=by
    rw [show a+5+(b+1)=a+3+(b+1)+1+1 by omega] at H
    exact (H.restrict i).restrict j₀
  apply Wave.common H₁
  apply minimum_valid (a:=a+2) H₁
  intro x X
  have K:=waste_active (H.restrict i) T.vary (show l≠j₀ by assumption) A X b
  rw [show a+3+1=a+4 by omega] at K
  have Y:=put_lt j₀ X
  have V:=(waste_branch H.lip i (a+4) b (put j₀ x)).trans (E _ (put_lt i Y))
  rw [pow_succ' _ (a+3),pow_succ' _ (a+2)] at V
  rw [pow_succ' _ (a+2)] at K
  unfold node
  rw [show a+2+1=a+3 by omega]
  omega

end Torus.Pencil.Arbor.Depth.Spill
