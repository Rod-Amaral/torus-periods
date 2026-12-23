import TorusFiveArborBraidOmit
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

theorem Corner.world' (K:Corner (Wave.matrix (a+2) f) δ (3^(a+2)) i u v w)
    (H:Feasible 3 (a+3) (n+1) z) (T:Tint 3 (a+3) (a+2) z f)
    (G:∀l:F,Two (a+1) (f ∘ put l) (δ l)):
    World 0 (a+1) n (a+3) (child z i) (f ∘ put i) u v:=by
  obtain ⟨U,V,W⟩:=K.dist
  have E:Two (a+1) (f ∘ put i) w:=K.miss ▸ G i
  have A:Feasible 3 (a+2) n (child z i):=H.restrict i
  have D:Binary (a+2) (f ∘ put i) u v:=E.binary U V W
  have I:Split 0 u (a+1) (f ∘ put i):=E.mixed _ V
  have J:Tint 3 (a+2) (a+1) (child z i) (f ∘ put i):=T.down H.lip i
  refine ⟨by simpa using A,by simpa using J,by simpa using D,U,I,?_⟩
  rw [zero_add]
  intro Q
  have P₁:=Shelter.root (a+2) (a+2) z f u
  have Z (l:F) (N:l≠i):Split 0 w (a+1) (f ∘ put l):=
    (G l).mixed _ (by rw [K.other l N];exact W.symm)
  have Y (l:F) (N:l≠i):Present 3 (a+2) (f ∘ put l) w:=by
    simpa [Present] using (Z l N).find
  constructor
  · exact P₁.shield.down H T (Visible.of_common V Y)
  · obtain ⟨y,Y₁,C⟩:=Y (i+1) (by simp)
    exact P₁.openAt.step H T ⟨i+1,by simp,y,Y₁,fun M=>V (M.symm.trans C)⟩
  intro _
  apply (P₁.rich (by omega)).down H T V Q
  intro l N j
  simpa using ((Z l N).down j).count.1

theorem Corner.fit (K:Corner (Wave.matrix (a+2) f) δ (3^(a+2)) i u v w)
    (H:Feasible 3 (a+3) n z) (T:Tint 3 (a+3) (a+2) z f):
    Fit 0 (a+1) (a+3) (child z i) (f ∘ put i) u:=by
  unfold Fit Scaled.Tight
  rw [zero_add]
  intro d D W r R x X C
  have E:=load_any (d:=a+2) H.free (put_lt i X) R
  rw [load_step H.lip,crossing_at T X C,K.side _ R] at E
  have V:=K.enough
  change _≤_+groupSize 3 (a+2) (f ∘ put i) u at V
  rw [show d=a+2 by omega,show a+1+1=a+2 by omega]
  omega

theorem Corner.route (K:Corner (Wave.matrix (a+2) f) δ (3^(a+2)) i u v w)
    (H:Feasible 3 (a+3) (n+1) z) (T:Tint 3 (a+3) (a+2) z f)
    (G:∀l:F,Two (a+1) (f ∘ put l) (δ l)):
    Trail.Path 0 (a+3) (a+2) (child z i) (f ∘ put i) u:=by
  apply walk (K.world' H T G) (K.fit H T) _ (by omega)
  rw [zero_add]
  exact K.majority

end Torus.Pencil.Arbor.Depth.Braid
