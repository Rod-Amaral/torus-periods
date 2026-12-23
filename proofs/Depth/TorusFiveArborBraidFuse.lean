import TorusFiveArborBraidReach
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

theorem quad_cost (J:1<d) (U:d≤b) (S:j₀≠0) (R:r≠0):
    gap a 0 j₀ z x+gap a 1 r z x+gap a d (1:F) z x+gap a d (2:F) z x ≤ waste 3 a b z x:=by
  let L:Finset (ℕ×F):={(0,j₀),(1,r),(d,1),(d,2)}
  have W:L⊆Allowed 3 (b+1):=by
    intro w M
    simp only [L,mem_insert,mem_singleton] at M
    rcases M with rfl|rfl|rfl|rfl
    · exact allowed_iff.mpr ⟨by omega,.inl S⟩
    · exact allowed_iff.mpr ⟨by omega,.inl R⟩
    · exact allowed_iff.mpr ⟨by omega,.inl one_ne_zero⟩
    exact allowed_iff.mpr ⟨by omega,.inl (by decide)⟩
  have K:=waste_part (z:=z) (x:=x) (a:=a) W
  unfold L at K
  rw [sum_insert (by simp [show 0≠d by omega]),sum_insert (by simp [show 1≠d by omega]),
    sum_insert (by simp;decide),sum_singleton] at K
  simpa only [add_assoc] using K

theorem over (H:Feasible 3 (a+2) n z) (U:d≤b) (J:1<d)
    (_X:x<3^(a+1)) (B:Break a d (child z i) x)
    (K:∀r:F,r≠0 → 3^a<gap (a+2) d r z (put i x)):
    2*3^(a+1)<waste 3 (a+2) b z (put i x):=by
  obtain ⟨_,s,r,S,R,L⟩:=B
  have A₁:=gap_branch H.lip i (a+1) 0 x s
  have A₂:=gap_branch H.lip i (a+1) 1 x r
  have G:=quad_cost (z:=z) (a:=a+2) (x:=put i x) J U S R
  have V:=K 1 one_ne_zero
  have W:=K 2 (by decide)
  rw [show a+1+1=a+2 by omega] at A₁ A₂
  rw [pow_succ']
  omega

end Torus.Pencil.Arbor.Depth.Braid
