import TorusFiveArborBranchRayFrostWalk
namespace Torus.Pencil.Arbor.Depth.BranchRay.Frost
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
open Torus.Pencil.Arbor.Depth.Trine
open Torus.Pencil.Arbor.Depth.Halves
variable {p s : ℕ} [Fact p.Prime] {U : Finset ℕ}
open Torus.Pencil.Arbor.Depth.Sector
variable {w w' q' : ℕ}
variable {e h h' o:ZMod 3}
open Torus.Pencil.Arbor.Depth.Canopy
open Torus.PrimeBudget
variable {R : ℕ}
variable {u₁ u₂ : ℕ}
open Torus.Pencil.Arbor.Depth.Quorum
open Torus.Pencil.Arbor.Depth.Chord
variable {l' C U₀ V₀:F} {N J₀ M M₀ b' x' y':ℕ}
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 5000
variable {V:Finset ℕ}
variable {L:F→Quorum.Poll} {D₀:Quorum.Poll}
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
open Torus.Pencil.Arbor.Depth.BranchRay.Zebra
variable {M₁:F→F→ℕ}
open Torus.Chain.Canopy.Last
open Torus.Pencil.Arbor.Depth.BranchRay.Fern
open Torus.Pencil.Arbor.Depth.BranchRay.Thicket
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.Jetty
variable {κ:F→F}


theorem Grove.mixed (G:Grove (m+1) z f A B C):Orchard.Mixed (m+3) f:=by
  intro i D₁ P
  have K:0<3^m:=by positivity
  have V (X:F) (P₁:12*3^m≤groupSize 3 (m+3) (f ∘ put i) X):D₁=X:=by
    obtain ⟨x,W⟩:=card_pos.mp (lt_of_lt_of_le (by omega:0<12*3^m) P₁)
    obtain ⟨Y,M⟩:=mem_filter.mp W
    exact (P _ (mem_range.mp Y)).symm.trans M
  exact G.ne ((V _ (G.down i).range.1).symm.trans (V _ (G.down i).swap.range.1))

theorem Path.aligned (G:Path 1 z f A B C)
    (J:14≤groupSize 3 3 (f ∘ put h) A) (P:PartialPrefix 3 4 6 z f A):
    38≤groupSize 3 4 f A ∧ Spire.Pressure 4 6 111 z f A:=by
  obtain ⟨x,X,D,W⟩:=((G.down h).price J).high
  have M:=Groups.price_step G.good.lip P (i:=h) X D 1
  have L (l:F):12≤groupSize 3 3 (f ∘ put l) A:=(G.down l).range.1
  have R:groupSize 3 3 (f ∘ put h) A + 24≤groupSize 3 4 f A:=by
    rw [row_sum (i:=h) 3 f A zero_ne_one]
    have :=L (h+1)
    have :=L (h-1)
    omega
  norm_num only [Nat.reduceAdd] at M
  exact ⟨by omega,P,_,put_lt h X,D,by omega⟩

theorem Grove.no_align (G:Grove 3 z f A B C)
    (J:14≤count27 f A i l h)
    (P:PartialPrefix 3 4 6 (localz z i l) (localf f i l) A):False:=by
  have W:=G.path.down i
  have U:=W.down l
  obtain ⟨K,L⟩:=U.aligned (h:=h) J P
  have R (o:F):36≤groupSize 3 4 ((f ∘ put i) ∘ put o) A:=(W.down o).range.1
  have V:groupSize 3 4 ((f ∘ put i) ∘ put l) A+72≤groupSize 3 5 (f ∘ put i) A:=by
    rw [row_sum (i:=l) 4 (f ∘ put i) A zero_ne_one]
    have :=R (l+1)
    have :=R (l-1)
    omega
  have E:Layer 5 1 6 z f:=plant G.good G.color
  have X:Layer 4 2 6 (child z i) (f ∘ put i):=E.down G.mixed i
  have F₁:=Spire.climb (K₀:=405) X L rfl (by omega) R (by norm_num;omega)
    (.inl (by norm_num;omega)) (by decide) (by norm_num;omega)
  have :=Spire.upper E (by decide) F₁
    (N₀:=108) (fun u=>(G.down u).range.1)
  norm_num at this

end Torus.Pencil.Arbor.Depth.BranchRay.Frost
