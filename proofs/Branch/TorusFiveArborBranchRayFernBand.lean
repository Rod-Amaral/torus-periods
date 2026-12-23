import TorusFiveArborBranchRayFernIsland
namespace Torus.Pencil.Arbor.Depth.BranchRay.Fern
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

def band (m:ℕ) (f g:ℕ→F) (A i B:F):Finset ℕ:=(pocket m f A i).filter fun x=>g x=B
def stripe (m:ℕ) (f g:ℕ→F) (A i B:F):ℕ:=(band m f g A i B).card

theorem stripe_sum (m:ℕ) (f g:ℕ→F) (A i:F):
    stripe m f g A i 0+stripe m f g A i 1+stripe m f g A i 2=matrix f m i A:=by
  simp only [stripe,band,card_filter,←sum_add_distrib]
  calc
    _ = ∑_∈pocket m f A i,1:=by
      apply sum_congr rfl
      intro w _
      exact (show ∀u:F,(if u=0 then 1 else 0)+(if u=1 then 1 else 0)+
        (if u=2 then 1 else 0)=1 by decide) (g w)
    _ = _:=by simp [pocket_size]

theorem stripe_point (P:0<stripe m f g A i B):
    ∃x<3^m,f (put i x)=A ∧ g (put i x)=B:=by
  unfold stripe at P
  obtain ⟨y,Y⟩:=card_pos.mp P
  obtain ⟨Y,C⟩:=mem_filter.mp Y
  obtain ⟨x,X,rfl⟩:=mem_image.mp Y
  obtain ⟨X₁,D⟩:=mem_filter.mp X
  exact ⟨x,mem_range.mp X₁,D,C⟩

theorem stripe_load (T:Tint 3 (m+1) d z f) (X:x<3^m)
    (Q:f (put i x)=A) (Y:tint 3 (d+1) z (put i x)=B) (r:F):
    Matrix.rays (stripe m f (tint 3 (d+1) z) A) i B r≤load (m+1) (d+1) r z (put i x):=by
  let g:=tint 3 (d+1) z
  have P (l:F) (I:l≠i):band m f g A l (B+r*(l-i))⊆track m f g A r (put i x):=by
    intro w W
    obtain ⟨L,V⟩:=mem_filter.mp W
    obtain ⟨U,C,E⟩:=pocket_info L
    refine mem_filter.mpr ⟨mem_range.mpr U,C,by rw [E,put_cast];exact I,?_⟩
    rw [E,put_cast,V,show g (put i x)=B from Y];ring
  have I:i≠i+1:=by simp
  have J:i≠i-1:=Ne.symm (by simp)
  have K:i+1≠i-1:=(show ∀i:F,i+1≠i-1 by decide) _
  apply le_trans _ (track_load T (put_lt i X) Q r)
  rw [rays_ext _ I J K,stripe,stripe,←card_union_of_disjoint]
  · exact card_le_card (union_subset (P _ I.symm) (P _ J.symm))
  apply disjoint_left.mpr
  intro u U V
  exact K ((pocket_info (mem_filter.mp U).1).2.2.symm.trans (pocket_info (mem_filter.mp V).1).2.2)

end Torus.Pencil.Arbor.Depth.BranchRay.Fern
