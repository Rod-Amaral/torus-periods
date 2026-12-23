import TorusFiveArborBraidInduction
namespace Torus.Pencil.Arbor.Depth.Braid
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
open Torus.Pencil.Arbor.Depth.Wave Torus.Pencil.Arbor.Depth.Trail
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay
open Torus.Pencil.Arbor.Depth.Duet
variable {N H₀:ℕ} {a₁ a₂ j₀:ZMod 3} {δ:F→F}
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

theorem height (H:Feasible 3 (a+3) (a+3+(b+1)) z)
    (E:Account 3 (a+3) b 2 z C):5*(a+3)≤2*(a+3+(b+1))+1:=by
  induction b generalizing z C with
  | zero=>
    have:=Wave.supported H
    omega
  | succ b ih=>
    by_cases Q:Quiet 3 (a+3) z
    · have R:Feasible 3 (a+3) (a+3+(b+1)) (Tree.cut 3 (a+3) z):=H.cut Q
      have U:∀x<3^(a+3),waste 3 (a+3) b (Tree.cut 3 (a+3) z) x≤2*3^(a+2):=
        fun _ X=>(waste_shift H.lip Q X b).trans (Early.account_waste H.lip E X)
      have:=ih R (Wave.minimum_valid R U)
      omega
    exact nonquiet_height H Q E

theorem limit_height (H:Feasible 3 (a+3) (a+3+(b+1)) z)
    (W:∀x<3^(a+3),waste 3 (a+3) b z x≤2*3^(a+2)):
    5*(a+3)≤2*(a+3+(b+1))+1:=height H (Wave.minimum_valid H W)

theorem deficit (H:Feasible 3 (a+3) (a+3+(b+1)) z)
    (L:2*(a+3+(b+1))+1<5*(a+3)):
    ∃x<3^(a+3),2*3^(a+2)<waste 3 (a+3) b z x:=by
  by_contra! R
  exact L.not_ge (limit_height H R)

theorem no_cheap729 (H:Feasible 3 6 14 z):∃x<729,487≤waste 3 6 7 z x:=
  deficit (a:=3) (b:=7) H (by decide)

end Torus.Pencil.Arbor.Depth.Braid
