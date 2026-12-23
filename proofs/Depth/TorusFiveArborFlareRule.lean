import TorusFiveArborFlareRow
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

theorem must_freeze (H:Feasible 3 (k+a+3) (2*(k+a+3)+c) z)
    (T:Tint 3 (k+a+3) (a+2) z f)
    (J:∀i:F,∃w:F,groupSize 3 (k+a+2) (f ∘ put i) w=0)
    (Y:2*c<a+2+min k 2):ConstantClass (k+a+3) (a+2) f:=by
  by_contra Q
  exact Y.not_ge (height H T J Q)

theorem frozen729 (H:Feasible 3 6 14 z) (T:Tint 3 6 t z f)
    (J:∀i:F,∃w:F,groupSize 3 5 (f ∘ put i) w=0) (L:3≤t) (U:t≤5):
    ∃x:ℕ,x<729 ∧ ∀y:ℕ,y<729→(3:ℤ)^t∣(y:ℤ)-x→(3:ℤ)^(t+1)∣z y-z x:=by
  have E:ConstantClass 6 t f:=by
    interval_cases t
    · exact must_freeze (k:=2) (a:=1) (c:=2) H T J (by decide)
    · exact must_freeze (k:=1) (a:=2) (c:=2) H T J (by decide)
    · exact must_freeze (k:=0) (a:=3) (c:=2) H T J (by decide)
  obtain ⟨x,X,P⟩:=E
  exact ⟨x,X,fun y Y K=>(T.diff X Y).mp (P y Y K).symm⟩

theorem final_level (H:Feasible 3 (a+3) (2*(a+3)+c) z) (T:Tint 3 (a+3) (a+2) z f)
    (J:∀i:F,∃w:F,groupSize 3 (a+2) (f ∘ put i) w=0)
    (R:¬ConstantClass (a+3) (a+2) f):5*(a+3)≤2*(2*(a+3)+c)+1:=by
  have P:=height (k:=0) (a:=a) (c:=c) (z:=z) (f:=f)
    (by simpa using H) (by simpa using T) (by simpa using J) (by simpa using R)
  omega

end Torus.Pencil.Arbor.Depth.Flare
