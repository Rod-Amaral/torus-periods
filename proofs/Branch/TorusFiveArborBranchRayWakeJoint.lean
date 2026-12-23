import TorusFiveArborBranchRayWakeCount
namespace Torus.Pencil.Arbor.Depth.BranchRay.Wake
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Arbor.Depth.Sector Torus.Pencil.Arbor.Depth.BranchRay
variable {p a b j k t d h s n x y q w v : ℕ} [Fact p.Prime] {z g:ℕ→ℤ}
local notation "F" => ZMod p
variable {i l r u o : ZMod p} {U V:Finset ℕ}
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {σ:ℕ→ℕ}
variable {f:ℕ→ZMod p} {v₁ v₂:ZMod p}
open Torus.Pencil.Arbor.Depth.Reciprocal
variable {e c q' w' : ℕ} {X Z:ℤ}

open Torus.Pencil.Arbor.Depth.BranchRay.Moment
open Torus.Pencil.Arbor.Depth.BranchRay.Tide

/-- The count of facing exterior points directly gives the prime power
dividing each joint cell. No density at a prescribed depth is needed. -/
theorem divisibility (H:Free p (b+1) n z) (P:Facing p (b+1) d r z V U) (R:r≠0)
    (L:0<b) (A:x∈V) (G:∀x∈V,∀y∈V,(p:ℤ)^1∣(y:ℤ)-x)
    (N:∀x∈V,Narrow p d r z x V) (C:p^a<#U):
    p^a∣(Sheaf.joint p 2 d z x V).card:=by
  rw [←Tide.joint (G x A) r.val]
  exact Wake.power H P R G N (by omega:b-1+1=b) (by decide) A
    (ZMod.natCast_zmod_val r) (fun w W=>(P.hits _ A _ W).2) C

theorem colours (H:Free p (b+1) n z) (P:Facing p (b+1) d r z V U) (R:r≠0)
    (C:p^a<#U) (B:Block p 2 h σ z g) (E:2+h=b+1) (I:∀x<p^h,σ x∈V)
    (G:∀x∈V,∀y∈V,(p:ℤ)^1∣(y:ℤ)-x) (N:∀x∈V,Narrow p d r z x V)
    (T:Tint p h e g f) (D:e<d) (u:F):p^a∣groupSize p h f u:=by
  refine Sheaf.merge T D (fun x X=>?_) u
  rw [←Sheaf.inner B X I (by rw [E];exact P.inside)]
  exact divisibility H P R (by omega) (I _ X) G N C

end Torus.Pencil.Arbor.Depth.BranchRay.Wake
