import TorusFiveArborQuotaInner
namespace Torus.Pencil.Arbor.Depth.Quota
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
open Torus.Pencil.Arbor.Depth.Quorum
variable {L:F→Quorum.Poll} {D:Quorum.Poll} {c g₁ g₂:ℕ} {U V:Finset ℕ} {o₁ o₂:ℕ}
open Torus.Pencil.Arbor.Depth.Bloom Torus.Pencil.Arbor.Depth.Reserve

theorem row_data :∀x:Fin 82,35≤x.val→
    3*Torus.PrimeBudget.cost 3 4 (x.val-1)<317+x.val→
    3*x.val+135+x.val≤3*Torus.PrimeBudget.cost 3 4 (x.val-1):=by decide +kernel

theorem row_cap :∀x:Fin 244,120≤x.val→
    1215+x.val<3*Torus.PrimeBudget.cost 3 5 (x.val-1)+133:=by decide +kernel

theorem row_plain :∀x:Fin 120,103≤x.val→
    5*x.val+1215+x.val≤810+3*Torus.PrimeBudget.cost 3 5 (x.val-1):=by decide +kernel

theorem no_solid (G:Bill d 3 f u z p) (L:240≤e) (J:e≤316)
    (Q:3*p≤e+groupSize 3 4 f u):
    3*groupSize 3 4 f u+135≤e:=by
  by_cases P:35≤groupSize 3 4 f u
  · have R:groupSize 3 4 f u≤81:=group_le
    have B:=G.cost (by norm_num only;omega)
    norm_num only at B
    have S:=row_data ⟨_,Nat.lt_succ_of_le R⟩ P (by simp only;omega)
    simp only at S
    omega
  omega

end Torus.Pencil.Arbor.Depth.Quota
