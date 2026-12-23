import TorusFiveArborFlarePair
namespace Torus.Pencil.Arbor.Depth.Flare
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
open Torus.Pencil.Arbor.Depth.Braid Torus.Pencil.Arbor.Depth.Trine
variable {c:ℕ}

theorem walk_row (H:Feasible 3 (k+a+3) (n+1) z) (T:Tint 3 (k+a+3) (a+2) z f)
    (D:Binary (k+a+2) (f ∘ put i) u v) (U:u≠v)
    (I:Split k u (a+1) (f ∘ put i)) (V:u≠w)
    (Z:∀l:F,l≠i→Split k w (a+1) (f ∘ put l)):
    World k (a+1) n (a+3) (child z i) (f ∘ put i) u v:=by
  have A:Feasible 3 (k+a+2) n (child z i):=H.restrict i
  have J:Tint 3 (k+a+2) (a+1) (child z i) (f ∘ put i):=T.down H.lip i
  refine ⟨A,J,D,U,I,?_⟩
  rw [←add_assoc k a 1]
  intro Q
  have P₁:=Shelter.root (k+a+2) (a+2) z f u
  have Y (l:F) (N:l≠i):Present 3 (k+a+2) (f ∘ put l) w:=(Z l N).find
  constructor
  · exact P₁.shield.down H T (Visible.of_common V Y)
  · obtain ⟨y,Y₁,C⟩:=Y (i+1) (by simp)
    exact P₁.openAt.step H T ⟨i+1,by simp,y,Y₁,fun M=>V (M.symm.trans C)⟩
  intro _
  apply (P₁.rich (by omega)).down H T V Q
  intro l N j
  exact ((Z l N).down j).count.1

theorem fit_row (H:Feasible 3 (k+a+3) n z) (T:Tint 3 (k+a+3) (a+2) z f)
    (A:∀r:F,r≠0→3^(k+a+2)≤beam (Wave.matrix (k+a+2) f) i u r+
      groupSize 3 (k+a+2) (f ∘ put i) u):
    Fit k (a+1) (a+3) (child z i) (f ∘ put i) u:=by
  unfold Fit Scaled.Tight
  rw [←add_assoc k a 1]
  intro d D W r R x X C
  have E:=load_any (d:=a+2) H.free (put_lt i X) R
  rw [load_step H.lip,crossing_at T X C] at E
  have :=A r R
  rw [show d=a+2 by omega]
  simp only [show k+a+1+1=k+a+2 by omega] at E ⊢
  omega

end Torus.Pencil.Arbor.Depth.Flare
