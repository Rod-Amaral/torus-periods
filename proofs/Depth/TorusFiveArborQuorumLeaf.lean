import TorusFiveArborQuorumJoin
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

def leaf (u v:F):Poll:=
  ⟨fun w=>if w=u then 1 else 0,fun w=>if w=u ∨ w=v then 1 else 0⟩

theorem leaf_scale (I:u≠v):Scale 1 (leaf u v):=by
  constructor
  · simp [leaf]
  · have R:∀u v:F,u≠v→∑w:F,(leaf u v).seen w=2*1:=by decide +kernel
    exact R _ _ I
  · intro w
    simp only [leaf]
    split_ifs <;> simp_all
  · intro w
    simp only [leaf]
    split <;> decide
  intro i l _ X _ _ P Q
  simp only [leaf] at P Q
  split_ifs at P Q <;> grind

theorem empty_pack :Pack a f u s 0:=by
  exact ⟨∅,rfl,by simp,by simp⟩

theorem one_pack (M:Mark a f u s x):Pack a f u s 1:=by
  exact ⟨{x},card_singleton _,by simpa using M,by simp⟩

theorem twice (P:groupSize 3 1 f u=2):Pack 0 f u 1 1:=by
  obtain ⟨x,X,y,Y,J⟩:=Finset.one_lt_card.mp (show 1<groupSize 3 1 f u by omega)
  obtain ⟨A,B⟩:=mem_filter.mp X
  obtain ⟨C,E⟩:=mem_filter.mp Y
  exact one_pack (x:=x) ⟨mem_range.mp A,B,fun _=>⟨y,mem_range.mp C,E,J.symm,by simp⟩⟩

theorem some_one (P:0<groupSize 3 1 f u):Pack 0 f u 0 1:=by
  obtain ⟨x,X,V⟩:=Wave.present_iff.mpr P
  exact one_pack (x:=x) ⟨X,V,by simp⟩

end Torus.Pencil.Arbor.Depth.Quorum
