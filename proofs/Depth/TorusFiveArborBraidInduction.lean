import TorusFiveArborBraidBase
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

theorem twin (H:Feasible 3 (a+3) (a+3+(b+1)) z) (Q:¬Quiet 3 (a+3) z)
    (E:Account 3 (a+3) b 2 z C) (T:Tint 3 (a+3) (a+2) z f):∃w:F,Two (a+2) f w:=by
  induction a generalizing z C f with
  | zero=>exact base H Q E T
  | succ a ih=>
    have h:1<a+1+3:=by omega
    have I:=(odd_index h (by decide:2<3)).trans (H.index_le h)
    apply unite H T _ (fun _ X=>Early.account_waste H.lip E X) (by omega)
    intro i
    have Q₁:=Early.row_live (by decide) H E (by decide) Q (Wave.fast_prefix H E Q).flat i
    rw [show a+1+3+(b+1)=a+3+(b+1)+1 by omega] at H
    exact ih (H.restrict i) Q₁ (E.descend H.lip (by omega) i) (T.down H.lip i)

theorem nonquiet_height (H:Feasible 3 (a+3) (a+3+(b+1)) z) (Q:¬Quiet 3 (a+3) z)
    (E:Account 3 (a+3) b 2 z C):5*(a+3)≤2*(a+3+(b+1))+1:=by
  obtain ⟨f,T⟩:=(Wave.fast_prefix H E Q).tint
  obtain ⟨w,W⟩:=twin H Q E T
  obtain ⟨u,v,N,R,S⟩:∃u v:F,u≠v ∧ u≠w ∧ v≠w:=by
    exact (by decide:∀w:F,∃u v:F,u≠v ∧ u≠w ∧ v≠w) w
  have h:1<a+3:=by omega
  have I:=(odd_index h (by decide:2<3)).trans (H.index_le h)
  let c:=b+1-(a+3)
  have D:Feasible 3 (0+(a+2)+1) (2*(0+(a+2)+1)+c) z:=by
    rw [show 2*(0+(a+2)+1)+c=a+3+(b+1) by unfold c;omega,zero_add]
    exact H
  have K:=Trail.height (f:=f) (k:=0) (t:=a+2) (c:=c) D (by simpa using T)
    (by simpa using W.binary N R S) N (W.mixed _ R)
  unfold c at K
  omega

end Torus.Pencil.Arbor.Depth.Braid
