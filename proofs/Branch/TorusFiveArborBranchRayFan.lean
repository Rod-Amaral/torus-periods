import TorusFiveArborCanopyStrict
import TorusFiveArborBranchRayResult
namespace Torus.Pencil.Arbor.Depth.BranchRay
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

def fan (m d:ℕ) (r:F) (z:ℕ→ℤ) (i:F) (x:ℕ):Finset ℕ:=
  (range (3^(m+1))).filter fun y=>(y:F)≠i ∧
    matchAt 3 d 0 r ((y:ℤ)-put i x) (z y-z (put i x))

theorem fan_small (M:Sector.Shield 3 (m+1) t D z f A) (H:Lip 3 z)
    (Z:PartialPrefix 3 m D (child z i) (g ∘ put i) A)
    (K:t<d) (V:d<D) (X:x<3^m) (C:f (put i x)=A) (I:g (put i x)=A) (R:r≠0):
    (fan m d r z i x).card+groupSize 3 m (g ∘ put i) A≤3^m:=by
  have E:Disjoint (fan m d r z i x) (band 3 m g i A):=by
    apply disjoint_left.mpr
    intro w W Y
    obtain ⟨u,_,rfl⟩:=mem_image.mp Y
    exact (mem_filter.mp W).2.1 (put_cast _ _)
  rw [←band_card,←card_union_of_disjoint E]
  have L:fan m d r z i x ⊆ range (3^(m+1)):=filter_subset _ _
  have P:=union_subset L (band_subset (φ:=g) i A)
  apply M d K V r R _ (put_lt i X) C 0 (Nat.zero_lt_succ _) _ P
  intro w W
  refine ⟨by simp,?_⟩
  rcases mem_union.mp W with Y|Y
  · exact (mem_filter.mp Y).2.2
  exact band_slope H Z V.le X I (by simp [matchAt]) _ Y

theorem fan_witness (L:0<(fan m d r z i x).card):
    ∃l:F,l≠i ∧ ∃y<3^m,
      matchAt 3 d 0 r ((put i x:ℤ)-put l y) (z (put i x)-z (put l y)):=by
  obtain ⟨w,W⟩:=card_pos.mp L
  obtain ⟨U,N,V⟩:=mem_filter.mp W
  obtain ⟨l,y,Y,rfl⟩:=breakdown (mem_range.mp U)
  rw [put_cast] at N
  refine ⟨l,N,y,Y,?_⟩
  simpa only [matchAt,neg_sub,←mul_neg] using (Int.ModEq.neg V)
end Torus.Pencil.Arbor.Depth.BranchRay
