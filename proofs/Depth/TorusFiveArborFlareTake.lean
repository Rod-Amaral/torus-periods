import TorusFiveArborFlareInside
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

theorem toll (H:Feasible 3 (k+t+2) (2*(k+t+2)+c) z)
    (T:Tint 3 (k+t+2) (t+1) z f)
    (G:Path k (t+2) (t+1) (child z i) (f ∘ put i) u)
    (M:3^(k+t+1)<2*groupSize 3 (k+t+1) (f ∘ put i) u)
    (P:groupSize 3 (k+t+1) (f ∘ put i) u+2*3^(k+t)≤groupSize 3 (k+t+2) f u):
    t+1+min k 2≤2*c:=by
  cases k with
  | zero=>
    rw [zero_add] at H T M P
    have X:0<3^t:=by positivity
    have:=charge H T G M (by omega)
    omega
  | succ k=>exact upper H T G M P

theorem corner_route (K:Braid.Corner (Wave.matrix (k+a+2) f) δ (3^(k+a+2)) i u v w)
    (H:Feasible 3 (k+a+3) n z) (T:Tint 3 (k+a+3) (a+2) z f)
    (G:∀l:F,Pair k (a+1) (f ∘ put l) (δ l)):
    Path k (a+3) (a+2) (child z i) (f ∘ put i) u:=by
  obtain ⟨U,V,W⟩:=K.dist
  have E:Pair k (a+1) (f ∘ put i) w:=K.miss ▸ G i
  have D:Binary (k+a+2) (f ∘ put i) u v:=absent_binary E.absent U V W
  have Z (l:F) (N:l≠i):Split k w (a+1) (f ∘ put l):=
    (G l).mixed _ (by rw [K.other l N];exact W.symm)
  have L:=walk_row (H.raise_height (Nat.le_succ n)) T D U (E.mixed _ V) V Z
  apply Trail.walk L (fit_row H T _) K.majority (by omega)
  intro r R
  rw [K.side _ R]
  exact K.enough

end Torus.Pencil.Arbor.Depth.Flare
