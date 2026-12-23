import TorusFiveArborQuorumPack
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

theorem Pack.join {b:F→ℕ} (H:∀i:F,Pack a (f ∘ put i) u s (b i)):
    Pack (a+1) f u s (∑i:F,b i):=by
  choose U C G I using H
  let V:F→Finset ℕ:=fun i=>(U i).image (put i)
  have D:(↑(univ:Finset F):Set F).PairwiseDisjoint V:=by
    intro i _ l _ R
    apply disjoint_left.mpr
    intro x X Y
    obtain ⟨j,_,rfl⟩:=mem_image.mp X
    obtain ⟨k,_,E⟩:=mem_image.mp Y
    exact R (by simpa only [put_cast] using congrArg (fun x:ℕ=>(x:F)) E.symm)
  refine ⟨univ.biUnion V,?_,?_,?_⟩
  · rw [card_biUnion D]
    exact sum_congr rfl (fun i _=>(card_image_of_injective _ (put_injective i)).trans (C i))
  · intro y Y
    obtain ⟨i,_,X⟩:=mem_biUnion.mp Y
    obtain ⟨x,Z,rfl⟩:=mem_image.mp X
    exact (G i x Z).lift
  intro x X y Y W
  obtain ⟨i,_,J⟩:=mem_biUnion.mp X
  obtain ⟨l,_,K⟩:=mem_biUnion.mp Y
  obtain ⟨x,S,rfl⟩:=mem_image.mp J
  obtain ⟨y,T,rfl⟩:=mem_image.mp K
  obtain rfl:=same_put W
  exact congrArg _ (I _ _ S _ T (one_less W))

theorem Model.join (H:∀i:F,Model a (f ∘ put i) (L i)) (G:Rules (3^a) L):
    Model (a+1) f (merge L):=by
  constructor
  · rw [pow_succ']
    exact G.scale
  · exact fun u=>Pack.join (fun i=>(H i).win u)
  · exact fun u=>Pack.join (fun i=>(H i).seen u)
  intro u
  rw [sizes]
  change _=(∑i:F,(L i).win u)+(∑i:F,(L i).seen u)
  rw [←sum_add_distrib]
  exact sum_congr rfl (fun i _=>(H i).count u)

end Torus.Pencil.Arbor.Depth.Quorum
