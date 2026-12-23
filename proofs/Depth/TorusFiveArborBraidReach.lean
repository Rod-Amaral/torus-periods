import TorusFiveArborBraidLeaf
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

theorem reaches (H:Feasible 3 (a+2) n z) (T:Tint 3 (a+2) (a+1) z f)
    (V:Binary (a+2) f u v) (N:u≠v) (S:Split 0 u (a+1) f)
    (M:3^(a+2)<2*groupSize 3 (a+2) f u)
    (G:Trail.Path 0 (d+1) (a+2) z f u) (J:a+1<d):
    ∃x<3^(a+2),f x=u ∧ Break (a+1) d z x:=by
  induction a generalizing z f with
  | zero=>exact bottom (H.raise_height (Nat.le_succ n)) T V N S (by norm_num only at M;omega) G J
  | succ a ih=>
    obtain ⟨i,I,_,Y⟩:=G.2
    rw [zero_add,show a+1+1=a+2 by omega] at I
    have B:3^(a+2)<2*groupSize 3 (a+2) (f ∘ put i) u:=by
      rw [show a+1+2=a+2+1 by omega,pow_succ'] at M
      omega
    obtain ⟨x,X,C₀,E⟩:=ih ((H.raise_height (Nat.le_succ n)).restrict i) (T.down H.lip i)
      (V.down i) (S.down i) B Y (by omega)
    have P:=G.share
    rw [zero_add,show a+1+1=a+2 by omega] at P
    exact ⟨_,put_lt i X,C₀,wrap H.lip T P J X C₀ E⟩

end Torus.Pencil.Arbor.Depth.Braid
