import TorusFiveArborSpillJoin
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

theorem one_only (H:Feasible 3 (a+5) (a+5+(b+1)) z)
    (Q:¬Quiet 3 (a+5) z) (P₁:¬Active (root 3 z))
    (E:Cheap (a+4) b z) (U:Clean (a+3) z i j₀) (G:Quiet 3 (a+3) (node z i j₀)):
    ¬Quiet 3 (a+3) (Torus.Tree.cut 3 (a+3) (node z i j₀)):=by
  intro T
  have B:=supported (a:=a+2) H
  have H₁:Feasible 3 (a+3) (a+3+(b+1)) (node z i j₀):=by
    rw [show a+5+(b+1)=a+3+(b+1)+1+1 by omega] at H
    exact (H.restrict i).restrict j₀
  obtain ⟨x,X,W⟩:=short_all H₁
  have Z:=put_lt i (put_lt j₀ X)
  have V:=E _ Z
  have M:=principal H Q P₁ Z
  have D:=inside (a:=a+2) H.lip P₁ U G T X
  have J:=join H.lip (by omega:1≤b) G T X
  rw [show a+3+2=a+5 by omega] at J
  rw [show a+2+2=a+4 by omega,show a+2+3=a+5 by omega] at D
  rw [show a+4+1=a+5 by omega] at V M
  rw [pow_add] at V M D
  norm_num only at V M D
  omega

end Torus.Pencil.Arbor.Depth.Spill
