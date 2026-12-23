import TorusFiveArborQuorumLeaf
namespace Torus.Pencil.Arbor.Depth.Quorum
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
variable {c:ℕ}
variable {L:F→Poll} {D:Poll}

theorem scored (I:u≠v) (B:Binary 1 f u v) (P:groupSize 3 1 f u=2)
    (Q:groupSize 3 1 f v=1):Model 0 f (leaf u v):=by
  constructor
  · exact leaf_scale I
  · intro w
    simp only [leaf]
    split
    · subst w;exact twice P
    exact empty_pack
  · intro w
    simp only [leaf]
    split
    · rename_i h
      rcases h with rfl|rfl <;> apply some_one <;> omega
    exact empty_pack
  intro w
  change groupSize 3 1 f w=_
  by_cases X:w=u
  · subst w;simp [leaf,P]
  by_cases Y:w=v
  · subst w;simp [leaf,Q,I.symm]
  simp [leaf,X,Y,Braid.apart B X Y]

theorem start (H:Feasible 3 1 n z) (T:Tint 3 1 0 z f) (Q:¬ConstantClass 1 0 f):
    ∃D:Poll,Model 0 f D:=by
  obtain ⟨x,X,V⟩:∃x,x<3^1 ∧ f x≠f 0:=by
    by_contra! L
    exact Q ⟨0,by decide,fun y Y _=>L y Y⟩
  have E:0<groupSize 3 1 f (f x):=Wave.present_iff.mp ⟨x,X,rfl⟩
  have R:0<groupSize 3 1 f (f 0):=Wave.present_iff.mp ⟨0,by decide,rfl⟩
  have D:Woven 0 (f x) (f 0) 0 f:=⟨E,R⟩
  have B:Binary 1 f (f x) (f 0):=D.binary V H T
  have K:=B.total V
  norm_num only at K
  by_cases L:groupSize 3 1 f (f x)=2
  · exact ⟨_,scored V B L (by omega)⟩
  exact ⟨_,scored V.symm (fun _ X=>(B _ X).symm) (by omega) (by omega)⟩

end Torus.Pencil.Arbor.Depth.Quorum
