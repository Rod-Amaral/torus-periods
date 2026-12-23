import TorusFiveArborBranchRayHarborMoment
namespace Torus.Pencil.Arbor.Depth.BranchRay.Harbor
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
open Torus.Pencil.Arbor.Depth.BranchRay.Frost
open Torus.Pencil.Arbor.Depth.BranchRay.Floe
open Torus.Pencil.Arbor.Depth.BranchRay.Ice
open Torus.Pencil.Arbor.Depth.BranchRay.Rime
variable {u₀ v₀:ℤ} {I J O α β γ:F}
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Porch
variable {h₀ h₁:F}
open Torus.Pencil.Arbor.Depth.BranchRay.Frostline
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {σ:ℕ→ℕ} {Z:ℕ→ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Firth
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ m₁ m₂ m₃:ℕ}
open Torus.Pencil.Arbor.Depth.BranchRay.Fen
open Torus.Pencil.Arbor.Depth.Shoal
open Torus.Pencil.Arbor.Depth.BranchRay.Ferry
open Torus.Pencil.Arbor.Depth.BranchRay.Forest
open Torus.Pencil.Arbor.Depth.BranchRay.Forge
open Torus.Pencil.Arbor.Depth.BranchRay.Foray
open Torus.Pencil.Arbor.Depth.BranchRay.Glen
open Torus.Pencil.Arbor.Depth.BranchRay.Moment
open Torus.Pencil.Arbor.Depth.BranchRay.Glass
open Torus.Pencil.Arbor.Depth.Confluence
open Torus.Pencil.Arbor.Depth.BranchRay.Gate
open Torus.Pencil.Arbor.Depth.BranchRay.Gulf
open Torus.Pencil.Arbor.Depth.BranchRay.Glade
open Torus.Pencil.Arbor.Depth.BranchRay.Grotto
variable {δ:ℕ}
open Torus.Pencil.Arbor.Depth.BranchRay.Gale
open Torus.Pencil.Arbor.Depth.BranchRay.Guyot
open Torus.Pencil.Arbor.Depth.Reciprocal

theorem match_view (E:Tint 3 m d z g) (X:x<3^m) (Y:y<3^m)
    (Q:(q:F)=r) (A:g y-r*y=g x-r*x):Meets 3 d q z x y 1:=by
  have K:g y-g x=r*((y:F)-x):=by linear_combination A
  apply change_slope (p:=3) (j:=0) (s:=1) (by simp) (line_match E X Y K)
  rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
  simp [Q]

theorem diagonal_le (P:FlatView 3 (a+2) d q 2 z) (E:Tint 3 (a+2) d z g)
    (Q:(q:F)=r) (B:F):groupSize 3 (a+2) (fun y:ℕ=>g y-r*y) B≤3^(a+1):=by
  let V:=(range (3^(a+2))).filter (fun y:ℕ=>g y-r*y=B)
  change V.card≤_
  by_cases Z:V.Nonempty
  · obtain ⟨x,X⟩:=Z
    obtain ⟨X,J⟩:=mem_filter.mp X
    rw [pow_succ']
    apply reach (x:=x) P (filter_subset _ _)
    intro y Y
    obtain ⟨Y,K⟩:=mem_filter.mp Y
    exact match_view E (mem_range.mp X) (mem_range.mp Y) Q (K.trans J.symm)
  simp [not_nonempty_iff_eq_empty.mp Z]

theorem diagonal_eq (P:FlatView 3 (a+2) d q 2 z) (E:Tint 3 (a+2) d z g)
    (Q:(q:F)=r) (B:F):groupSize 3 (a+2) (fun y:ℕ=>g y-r*y) B=3^(a+1):=by
  have :=diagonal_le P E Q B
  have :=diagonal_le P E Q (B+1)
  have :=diagonal_le P E Q (B-1)
  have X:=Peak.three_labels (fun y:ℕ=>g y-r*y) (a+2) B one_ne_zero
  rw [pow_succ'] at X
  omega

theorem row (P:FlatView 3 (a+2) d q 2 z) (E:Tint 3 (a+2) d z g)
    (Q:(q:F)=r) (l B:F):matrix g (a+1) l B+Matrix.rays (matrix g (a+1)) l B r=3^(a+1):=by
  let v:=fun u:ℕ=>g u-r*u
  let t:=B-r*l
  have K:groupSize 3 (a+2) v t=3^(a+1):=diagonal_eq P E Q t
  have L (w:F):groupSize 3 (a+1) (v ∘ put w) t=matrix g (a+1) w (t+r*w):=by
    unfold matrix groupSize
    simp only [v,Function.comp_apply,put_cast,sub_eq_iff_eq_add]
  rw [row_sum (i:=l) (a+1) v t zero_ne_one,L,L,L,show t+r*l=B by unfold t;ring,
    show t+r*(l+1)=B+r by unfold t;ring,show t+r*(l-1)=B-r by unfold t;ring] at K
  exact K
end Torus.Pencil.Arbor.Depth.BranchRay.Harbor
