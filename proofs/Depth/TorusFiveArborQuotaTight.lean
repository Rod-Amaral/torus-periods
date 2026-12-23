import TorusFiveArborQuotaData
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

theorem price_rule (x y z p h e:ℕ)
    (Q:3*p≤e+h) (J:e≤316) (K:3*(x+y+z)≤h)
    (A:x=0 ∨ h+6*x+72≤p) (B:y=0 ∨ h+6*y+72≤p) (C:z=0 ∨ h+6*z+72≤p)
    (W:0<x→0<y→0<z→5*h+216≤3*p) (S:0<x+y+z):
    3*h+16*(x+y+z)+135≤e:=by
  by_cases L:3≤x ∨ 3≤y ∨ 3≤z
  · have R:h+90≤p:=by omega
    omega
  by_cases U:2≤x ∨ 2≤y ∨ 2≤z
  · have R:h+84≤p:=by omega
    by_cases D:6≤x+y+z
    · have :=W (by omega) (by omega) (by omega)
      omega
    omega
  have R:h+78≤p:=by omega
  omega

theorem Bill.narrow (G:Bill d 3 f u z p) (L:240≤e) (J:e≤316)
    (Q:3*p≤e+groupSize 3 4 f u):
    3*groupSize 3 4 f u+16*solidCount 3 f u+135≤e:=by
  by_cases M:solidCount 3 f u=0
  · rw [M,mul_zero,add_zero]
    exact no_solid G L J Q
  have K:=triples 3 f u
  norm_num only at K
  rw [tree_sum f u 2] at M K ⊢
  have Y (i:F):solidCount 2 (f ∘ put i) u=0 ∨
      groupSize 3 4 f u+6*solidCount 2 (f ∘ put i) u+72≤p:=
    or_iff_not_imp_left.mpr fun R=>(G.solid_row (Nat.pos_of_ne_zero R)).2
  apply price_rule _ _ _ _ _ _ Q J K (Y 0) (Y 1) (Y 2) _ (Nat.pos_of_ne_zero M)
  intro X Y Z
  apply G.uniform
  intro i
  rcases Trio.cases3 i with rfl|rfl|rfl <;> assumption

end Torus.Pencil.Arbor.Depth.Quota
